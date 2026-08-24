import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import LeanEhpD3.Master
import LeanEhpD3.TheoremU
import LeanEhpD3.TheoremW
import LeanEhpD3.TheoremLambda
import LeanEhpD3.TheoremZ
import LeanEhpD3.LambdaQuad
import LeanEhpD3.V3
import LeanEhpD3.Quadratures
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.DeltaRoute2
import LeanEhpD3.DeltaRoute2Chord
import LeanEhpD3.DeltaRoute2Lambda
import LeanEhpD3.DeltaRoute2Wire
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaPrimeBound
import LeanEhpD3.ZoneBound
import LeanEhpD3.Geometric
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaClose
import LeanEhpD3.CoareaGof
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaLemmaB

/-!
# EHP conjecture — degree 3 (Lean interface)

Companion to `proof_d3_en.md`.

## What Lean proves here, without hypotheses

* the quadratures `W₁ = log((√3+√7)/2) + π/3` and `W₂ = (√7−1)/2` **exactly**
  (fundamental theorem of calculus, `Quadratures.W1_closed` / `W2_closed`);
* the octic minorant of the weight envelope and `W₃ ≥ 1.3256`
  (`Quadratures.W3_ge_k4`);
* hence Theorem W's zone-A bound `U_A ≤ 2.155` **computed from those integrals**
  (`TheoremW.UA_le`);
* Lemma S applied to the *actual* `S±` of any `RealNorm`, hence
  `0 ≤ Λ_log ≤ log(256/9)` and `U_A + U_B(Λ_log) < 19/5` **unconditionally**
  (`LambdaQuad.UA_add_UB_lt_U`);
* the improper FTC `Λ_log = ∫_{3/4}^{z₊} + ∫_{3/4}^{z₋}` (`LambdaQuad.Lambda_closed`);
* Lemma W analytic: `ŵ(β,z) ≤ ŵ₁(z)` on the zone-A chart (`WeightMono.what_le_wHatOne`);
* zone A: `I_A ≤ U_A` by `integral_mono` (`ZoneBound.IA_le_UA`);
* zone B: `I_B⁺ + I_B⁻ ≤ U_B(Λ_log)` (`ZoneBound.IB_le_UBof`);
* zone reduction: `I_A + I_B ≤ U_A + U_B(Λ_log)` (`ZoneBound.Iover_le`);
* the Beta constant `B(1/2,2/3) = ∫₀¹ x^{-1/2}(1-x)^{-1/3} dx ≥ 2.57`, from the
  improper integral itself (`BetaBound.Beta_ge`);
* the Route-1 threshold `(3/2) Δ_G/κ^{1/3} > 19/5` on `ε ∈ (0,1/5]`, from
  Theorem Δ′ (`DeltaPrimeBound.Mfun_ge`) and `DeltaRoute1.thr_gt_nineteen_fifths`;
* Theorem Δ′ itself: `M(ε) ≥ B(1/2,2/3) − 2 ε^{5/6}` (`DeltaPrimeBound.Mfun_ge`);
* the geometric comparison of the chart majorant `G + Dchart < L₀`
  (`Geometric.ellBound_lt_L0_of_gap`);
* Proposition V3 (`V3.prop_V3`).

## What is still assumed

| tag | content | status |
|-----|---------|--------|
| `DomainReductionD3` | Part I EH/Tao reduction + length identification with the Cardano working length | cited, **used** |

The closed form of `Λ_log` is proved as an improper integral
(`LambdaQuad.Lambda_closed`), and Lemma S is applied to the actual `S±`.
Zone A is bounded by `U_A` (`ZoneBound.IA_le_UA`) and zone B by `U_B(Λ_log)`
(`ZoneBound.IB_le_UBof`), so the chart integral `Iover` satisfies Theorem Z's
comparison without a remaining hypothesis. Theorem Δ′ is proved in
`DeltaPrimeBound`.

`Δ` is *defined* as `(3/2) Δ_G/κ^{1/3}` through Theorem Δ's representation
`Δ_G = 2^{1/3} ε^{1/6} M(ε)`, and both `U_A + U_B(Λ) < 19/5` and `19/5 < Δ`
are Lean theorems on Route 1 (`ε ∈ (0,1/5]`).  Route 2 on `[1/5,1/2]` uses
`thr₂` from `DeltaRoute2Wire` (`Route2_of_eps`), which is **unconditional**:
it depends only on `1/5 ≤ ε ≤ 1/2`, via `DeltaG_ge_DeltaGFlat` and
`gapFlat_route2_ge` (no symmetric-sum antitone hypothesis).
-/

namespace LeanEhpD3.Conjecture

open Real LeanEhpD3.Master LeanEhpD3.TheoremU LeanEhpD3.V3
open LeanEhpD3.TheoremZ LeanEhpD3.LambdaQuad
open LeanEhpD3.DeltaRoute1 LeanEhpD3.DeltaRoute2

/-! ## A1 — cited domain reduction -/

/-- A general monic cubic `z³ + a z² + b z + c`. -/
abbrev MonicCubic := LeanEhpD3.Geometric.MonicCubic

/--
Hypothesis: Part I domain reduction (the unique cited axiom).

* `reduce` — Eremenko–Hayman / Tao Prop. 1.2: a connected maximizer is
  critical-on-`E` and normalizable to the real Cardano branch.
* `length_eq` — Lemma 1 coarea of a general monic cubic equals the Lemma 1
  coarea of its Cardano reduction (translation / rotation invariance).
* `window` — the retained Lean chain closes on `ε ≤ 1/2` (Route 1 on `(0,1/5]`,
  Route 2 on `[1/5,1/2]`); the equality case `κ = 0` has `ε = 0`.

This three-field structure is the unique named Part I axiom
(EH/Tao domain reduction and length identity).  The comparison
`ell ≤ ellBound` on the family is the theorem `coarea_le_bound`.
The equality case `κ = 0` is `ell (z³−1) = L₀`, also a theorem.
-/
structure DomainReductionD3 where
  reduce : MonicCubic → RealNorm
  length_eq : ∀ p, LeanEhpD3.Geometric.ellCubic p =
      LeanEhpD3.Geometric.ell (reduce p)
  window : ∀ p, (reduce p).ε ≤ 1 / 2

/-! ## Remaining analytic links -/

/-- **A3.** Part VI Theorem Z: the Φ-chart `I_A + I_B` is bounded by Theorem W.
This is now a theorem (`ZoneBound.Iover_le`), not an assumption. -/
def ZoneReduction (p : RealNorm) (I : ℝ) : Prop :=
  I ≤ LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p)

/-- **A4.** Part VII Theorem Δ′, in the Route-1 window: the profile `M(ε)` of
Theorem Δ (`Δ_G = 2^{1/3} ε^{1/6} M(ε)`) is at least `B(1/2,2/3) − 2 ε^{5/6}`.

The constant is `LeanEhpD3.BetaBound.Beta`, i.e. the integral
`∫₀¹ x^{-1/2}(1-x)^{-1/3} dx` — not a decimal. -/
def DeltaPrimeRoute1 (ε M : ℝ) : Prop :=
  LeanEhpD3.BetaBound.Beta - 2 * ε ^ ((5 : ℝ) / 6) ≤ M

/-- Cardano data of a critical-on-`E` cubic in the Route-1 window `ε ∈ (0,1/5]`.
Theorem Δ′ is no longer an input: `M` is the integral `Mfun`. -/
structure StarInputs where
  /-- Cardano normalisation of the critical-on-`E` cubic. -/
  p : RealNorm
  /-- Strictly positive curvature (`ε > 0`, i.e. not `z³−1`). -/
  hpκ : 0 < p.κ
  hε : p.ε ≤ 1 / 5

namespace StarInputs

variable (h : StarInputs)

theorem eps_pos : 0 < h.p.ε :=
  h.p.eps_pos_of_kappa_pos h.hpκ

/-- Profile of Theorem Δ, `M(ε) = ∫₀^{1/ε} N(υ)(1-εν)^{-1/2} dυ`. -/
noncomputable def M : ℝ := LeanEhpD3.DeltaPrime.Mfun h.p.ε

/-- Theorem Δ′ for this cubic, proved in `DeltaPrimeBound`. -/
theorem theorem_Delta_prime : DeltaPrimeRoute1 h.p.ε h.M :=
  LeanEhpD3.DeltaPrimeBound.delta_prime_route1 h.eps_pos h.hε

/-- Normalized defect `ℐ/κ` as the Φ-chart of Theorem Z. -/
noncomputable def I : ℝ := LeanEhpD3.ZoneBound.Iover h.p h.eps_pos

/-- Zone reduction is the comparison `Iover ≤ U_A + U_B(Λ_log)`. -/
theorem zone_reduction : ZoneReduction h.p h.I :=
  LeanEhpD3.ZoneBound.Iover_le h.p h.eps_pos

/-- The logarithmic quadrature of this cubic. -/
noncomputable def Λ : ℝ := LambdaLog h.p

/-- The gain threshold of `(★)`, `Δ = (3/2) Δ_G/κ^{1/3}`, *computed* from
Theorem Δ's representation rather than assumed. -/
noncomputable def Δ : ℝ :=
  LeanEhpD3.DeltaRoute1.thr h.p.ε h.M

/-- The former hypothesis `19/5 < Δ` is now a theorem. -/
theorem delta_lower : (19 : ℝ) / 5 < h.Δ :=
  LeanEhpD3.DeltaRoute1.thr_gt_nineteen_fifths h.eps_pos h.hε h.theorem_Delta_prime

/-- Theorem U for this cubic: `U_A + U_B(Λ_log) < 19/5`. -/
theorem U_gap :
    LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof h.Λ < 19 / 5 :=
  UA_add_UB_lt_U h.p

end StarInputs

/-- Route-2 Cardano data on `[1/5,1/2]`. -/
structure StarInputsRoute2 where
  p : RealNorm
  hpκ : 0 < p.κ
  hε0 : (1 : ℝ) / 5 ≤ p.ε
  hε1 : p.ε ≤ 1 / 2

namespace StarInputsRoute2

variable (h : StarInputsRoute2)

theorem eps_pos : 0 < h.p.ε := h.p.eps_pos_of_kappa_pos h.hpκ

noncomputable def M : ℝ := LeanEhpD3.DeltaPrime.Mfun h.p.ε

noncomputable def I : ℝ := LeanEhpD3.ZoneBound.Iover h.p h.eps_pos

theorem zone_reduction : ZoneReduction h.p h.I :=
  LeanEhpD3.ZoneBound.Iover_le h.p h.eps_pos

noncomputable def Λ : ℝ := LambdaLog h.p

noncomputable def Δ : ℝ :=
  thr2 h.p.ε (DeltaG h.p.ε h.M)

theorem delta_lower : (19 : ℝ) / 5 < h.Δ :=
  Route2_of_eps h.hε0 h.hε1

theorem U_gap :
    LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof h.Λ < 19 / 5 :=
  UA_add_UB_lt_U h.p

end StarInputsRoute2

/-! ## Master gap -/

/--
**Master inequality `(★)`.**

`I ≤ U_A + U_B(Λ_log) < 19/5 < (3/2) Δ_G/κ^{1/3}`.

* the middle inequality is Theorem U, computed in Lean from `W₁, W₂, W₃` and
  Lemma S on the actual `S±` (`LambdaQuad.UA_add_UB_lt_U`);
* the right inequality is the Route-1 threshold, computed in Lean from the Beta
  integral.

Only the cited domain reduction A1 remains outside Lean.  The closed form of
`Λ_log`, the zone comparison `I_A + I_B ≤ U_A + U_B`, and Theorem Δ′ are
theorems.
-/
theorem master_gap (h : StarInputs) : h.I < h.Δ := by
  have hU := h.U_gap
  have hI : h.I ≤ LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof h.Λ := h.zone_reduction
  have hΔ : (19 : ℝ) / 5 < h.Δ := h.delta_lower
  linarith

/-- Route-2 master gap `(★)` on `[1/5,1/2]`. -/
theorem master_gap_route2 (h : StarInputsRoute2) : h.I < h.Δ := by
  have hU := h.U_gap
  have hI : h.I ≤ LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof h.Λ := h.zone_reduction
  have hΔ : (19 : ℝ) / 5 < h.Δ := h.delta_lower
  linarith

/-- Geometric comparison of Proposition 3: the chart defect is strictly below
`Δ_G`, hence `L = G + D < L₀` once `Δ_G = L₀ - G`. -/
theorem dchart_lt_gain (h : StarInputs) :
    LeanEhpD3.Geometric.Dchart h.p.κ h.I <
      LeanEhpD3.DeltaRoute1.DeltaG h.p.ε h.M :=
  LeanEhpD3.Geometric.dchart_lt_DeltaG h.hpκ (master_gap h)

/--
**Family theorem (Lean form).** Critical-on-`E` chain on the Route-1 window:
the Φ-chart defect is strictly below the gain, i.e. `D < Δ_G`.
-/
theorem ehp_d3_family_of_star (h : StarInputs) : h.I < h.Δ :=
  master_gap h

/-- Direct family statement with Route 1 / Route 2 case split on `ε`. -/
theorem ehp_d3_family {p : RealNorm} (hpκ : 0 < p.κ) (hε : p.ε ≤ 1 / 2) :
    LeanEhpD3.ZoneBound.Iover p (p.eps_pos_of_kappa_pos hpκ) <
      if p.ε ≤ (1 : ℝ) / 5 then
        thr p.ε (LeanEhpD3.DeltaPrime.Mfun p.ε)
      else
        thr2 p.ε (DeltaG p.ε (LeanEhpD3.DeltaPrime.Mfun p.ε)) := by
  by_cases hε5 : p.ε ≤ (1 : ℝ) / 5
  · simp only [if_pos hε5]
    exact master_gap ⟨p, hpκ, hε5⟩
  · simp only [if_neg hε5]
    have hε0 : (1 : ℝ) / 5 ≤ p.ε := le_of_lt (not_le.mp hε5)
    exact master_gap_route2 ⟨p, hpκ, hε0, hε⟩

theorem ehp_d3_family_route1 {p : RealNorm} (hpκ : 0 < p.κ) (hε : p.ε ≤ 1 / 5) :
    LeanEhpD3.ZoneBound.Iover p (p.eps_pos_of_kappa_pos hpκ) <
      thr p.ε (LeanEhpD3.DeltaPrime.Mfun p.ε) :=
  master_gap ⟨p, hpκ, hε⟩

theorem ehp_d3_family_route2 {p : RealNorm} (hpκ : 0 < p.κ)
    (hε0 : (1 : ℝ) / 5 ≤ p.ε) (hε1 : p.ε ≤ 1 / 2) :
    LeanEhpD3.ZoneBound.Iover p (p.eps_pos_of_kappa_pos hpκ) <
      thr2 p.ε (DeltaG p.ε (LeanEhpD3.DeltaPrime.Mfun p.ε)) :=
  master_gap_route2 ⟨p, hpκ, hε0, hε1⟩

/-- Chart majorant comparison: `G + Dchart < L₀` except at `z³−1`. -/
theorem ehp_d3_family_bound {p : RealNorm} (hpκ : 0 < p.κ) (hε : p.ε ≤ 1 / 2) :
    LeanEhpD3.Geometric.ellBound p (p.eps_pos_of_kappa_pos hpκ) <
      LeanEhpD3.Geometric.L0 := by
  by_cases hε5 : p.ε ≤ (1 : ℝ) / 5
  · exact LeanEhpD3.Geometric.ellBound_lt_L0_of_gap hpκ
      (by simpa using ehp_d3_family_route1 hpκ hε5)
  · have hε0 : (1 : ℝ) / 5 ≤ p.ε := le_of_lt (not_le.mp hε5)
    have hgap := ehp_d3_family_route2 hpκ hε0 hε
    have hD := LeanEhpD3.Geometric.dchart_lt_DeltaG hpκ (by
      simpa [thr2] using hgap)
    have hsplit := LeanEhpD3.Geometric.Gof_add_DeltaG p.ε
    simp only [LeanEhpD3.Geometric.ellBound, LeanEhpD3.Geometric.D] at *
    linarith

theorem ehp_d3_family_length {p : RealNorm} (hpκ : 0 < p.κ) (hε : p.ε ≤ 1 / 2) :
    LeanEhpD3.Geometric.ell p < LeanEhpD3.Geometric.L0 :=
  lt_of_le_of_lt (LeanEhpD3.CoareaClose.coarea_le_bound p hpκ hε)
    (ehp_d3_family_bound hpκ hε)

theorem ehp_d3_family_length_of_star (h : StarInputs) :
    LeanEhpD3.Geometric.ell h.p < LeanEhpD3.Geometric.L0 :=
  lt_of_le_of_lt (LeanEhpD3.CoareaClose.coarea_le_bound h.p h.hpκ (by linarith [h.hε]))
    (LeanEhpD3.Geometric.ellBound_lt_L0_of_gap h.hpκ (ehp_d3_family_route1 h.hpκ h.hε))

theorem ehp_d3_family_length_of_star_route2 (h : StarInputsRoute2) :
    LeanEhpD3.Geometric.ell h.p < LeanEhpD3.Geometric.L0 :=
  ehp_d3_family_length h.hpκ h.hε1

/--
**Full EHP `d = 3`.** Conditional only on the cited geometric package A1:
for every monic cubic, the coarea length of `{|p|=1}` is `≤ L₀`, and the
inequality is strict unless the reduction has `κ = 0` (the polynomial `z³−1`).
-/
theorem ehp_d3 (dr : DomainReductionD3) (p : MonicCubic) :
    LeanEhpD3.Geometric.ellCubic p ≤ LeanEhpD3.Geometric.L0 ∧
      (0 < (dr.reduce p).κ →
        LeanEhpD3.Geometric.ellCubic p < LeanEhpD3.Geometric.L0) := by
  constructor
  · rw [dr.length_eq p]
    by_cases hpκ : 0 < (dr.reduce p).κ
    · exact le_of_lt (ehp_d3_family_length hpκ (dr.window p))
    · have hκ0 : (dr.reduce p).κ = 0 :=
        le_antisymm (le_of_not_gt hpκ) (dr.reduce p).hκ
      rw [LeanEhpD3.Geometric.ell_eq_L0_of_kappa_eq_zero _ hκ0]
  · intro hpκ
    rw [dr.length_eq p]
    exact ehp_d3_family_length hpκ (dr.window p)

/-- Chart form of the full statement, for an already-reduced cubic. -/
theorem ehp_d3_of_reduction_and_star
    (dr : DomainReductionD3) (p : MonicCubic) (h : StarInputs)
    (hreduce : dr.reduce p = h.p) :
    LeanEhpD3.Geometric.ellCubic p < LeanEhpD3.Geometric.L0 := by
  rw [dr.length_eq p, hreduce]
  exact ehp_d3_family_length_of_star h

/-! ## Unconditional Lean content used by the chain -/

/-- Theorem U in certified form, for any Cardano normalisation. -/
theorem U_certified (p : RealNorm) :
    LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p) < U := by
  have h := UA_add_UB_lt_U p
  simpa [U] using h

/-- Zone-A contribution, from Lemma W and `integral_mono`. -/
theorem IA_certified (p : LeanEhpD3.TheoremZ.RealNorm) :
    LeanEhpD3.ZoneBound.IA p ≤ LeanEhpD3.TheoremW.UA :=
  LeanEhpD3.ZoneBound.IA_le_UA p

/-- Zone-B contribution, from the improper FTC and Corollary Λ₂. -/
theorem IB_certified (p : LeanEhpD3.TheoremZ.RealNorm) (hε : 0 < p.ε) :
    LeanEhpD3.ZoneBound.IBplus p hε + LeanEhpD3.ZoneBound.IBminus p ≤
      LeanEhpD3.TheoremW.UBof (LambdaLog p) :=
  LeanEhpD3.ZoneBound.IB_le_UBof p hε

/-- Chart integral of Theorem Z, bounded by Theorem U's ingredients. -/
theorem Iover_certified (p : LeanEhpD3.TheoremZ.RealNorm) (hε : 0 < p.ε) :
    LeanEhpD3.ZoneBound.Iover p hε ≤
      LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p) :=
  LeanEhpD3.ZoneBound.Iover_le p hε

/-- Logarithmic quadrature as an improper integral. -/
theorem Lambda_integral (p : LeanEhpD3.TheoremZ.RealNorm) (hε : 0 < p.ε) :
    LambdaLog p =
      (∫ z in ((3 : ℝ) / 4)..(p.zPlus hε), intgPlus p hε z) +
        ∫ z in ((3 : ℝ) / 4)..p.zMinus, intgMinus p z :=
  LeanEhpD3.LambdaQuad.Lambda_closed p hε
theorem UA_certified : LeanEhpD3.TheoremW.UA ≤ 2155 / 1000 :=
  LeanEhpD3.TheoremW.UA_le

/-- Exact value of `W₁`. -/
theorem W1_certified :
    LeanEhpD3.Quadratures.W1 = Real.log ((√3 + √7) / 2) + Real.pi / 3 :=
  LeanEhpD3.Quadratures.W1_closed

/-- Exact value of `W₂`. -/
theorem W2_certified : LeanEhpD3.Quadratures.W2 = (√7 - 1) / 2 :=
  LeanEhpD3.Quadratures.W2_closed

/-- Proved minorant of `W₃` (`k ≤ 4` octic). -/
theorem W3_certified : (13256 : ℝ) / 10000 ≤ LeanEhpD3.Quadratures.W3 :=
  LeanEhpD3.Quadratures.W3_ge_k4

/-- Proved minorant of the Part VII Beta constant, from the integral. -/
theorem Beta_certified : (257 : ℝ) / 100 ≤ LeanEhpD3.BetaBound.Beta :=
  LeanEhpD3.BetaBound.Beta_ge

/-- Route-1 gain threshold, certified above `U = 19/5` on `(0,1/5]`. -/
theorem Delta_certified {ε M : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (hM : DeltaPrimeRoute1 ε M) :
    U < LeanEhpD3.DeltaRoute1.thr ε M := by
  have h := LeanEhpD3.DeltaRoute1.thr_gt_nineteen_fifths hε0 hε hM
  simpa [U] using h

/-- Theorem Δ′: `M(ε) ≥ B − 2 ε^{5/6}` on `(0,1/5]`. -/
theorem DeltaPrime_certified {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    DeltaPrimeRoute1 ε (LeanEhpD3.DeltaPrime.Mfun ε) :=
  LeanEhpD3.DeltaPrimeBound.delta_prime_route1 hε0 hε

/-- Proposition V3: `Ξ < 3/4` on the Cardano domain with `a_min ≥ 1`. -/
theorem v3_Xi_lt_three_quarters (g amin : ℝ) (hg : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)))
    (hamin : (1 : ℝ) ≤ amin) :
    Xi g amin < (3 : ℝ) / 4 :=
  prop_V3 g amin hg hgdom hamin

/-- Machine-readable summary of what is proved without hypotheses. -/
structure LeanValidatedFragments where
  w1_exact : LeanEhpD3.Quadratures.W1 = Real.log ((√3 + √7) / 2) + Real.pi / 3
  w2_exact : LeanEhpD3.Quadratures.W2 = (√7 - 1) / 2
  w3_lower : (13256 : ℝ) / 10000 ≤ LeanEhpD3.Quadratures.W3
  uA_bound : LeanEhpD3.TheoremW.UA ≤ 2155 / 1000
  beta_lower : (257 : ℝ) / 100 ≤ LeanEhpD3.BetaBound.Beta
  theorem_U :
    ∀ (p : RealNorm),
      LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p) < U
  lambda_bracket :
    ∀ (p : RealNorm),
      0 ≤ LambdaLog p ∧ LambdaLog p ≤ Real.log ((256 : ℝ) / 9)
  zone_A :
    ∀ (p : RealNorm),
      LeanEhpD3.ZoneBound.IA p ≤ LeanEhpD3.TheoremW.UA
  zone_chart :
    ∀ (p : RealNorm) (hε : 0 < p.ε),
      LeanEhpD3.ZoneBound.Iover p hε ≤
        LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p)
  route1_threshold :
    ∀ {ε M : ℝ}, 0 < ε → ε ≤ 1 / 5 → DeltaPrimeRoute1 ε M →
      U < LeanEhpD3.DeltaRoute1.thr ε M
  theorem_Delta_prime :
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 5 →
      DeltaPrimeRoute1 ε (LeanEhpD3.DeltaPrime.Mfun ε)
  v3_on_domain :
    ∀ (g amin : ℝ), 0 < g →
      g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)) →
        (1 : ℝ) ≤ amin →
          Xi g amin < (3 : ℝ) / 4

def leanValidatedFragments : LeanValidatedFragments where
  w1_exact := W1_certified
  w2_exact := W2_certified
  w3_lower := W3_certified
  uA_bound := UA_certified
  beta_lower := Beta_certified
  theorem_U := fun p => U_certified p
  lambda_bracket := fun p => LambdaLog_bracket p
  zone_A := fun p => IA_certified p
  zone_chart := fun p hε => Iover_certified p hε
  route1_threshold := fun {_ _} hε0 hε hM => Delta_certified hε0 hε hM
  theorem_Delta_prime := fun {_} hε0 hε => DeltaPrime_certified hε0 hε
  v3_on_domain := fun g amin hg hd ha =>
    v3_Xi_lt_three_quarters g amin hg hd ha

end LeanEhpD3.Conjecture
