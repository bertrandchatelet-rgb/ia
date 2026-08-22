import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LeanEhpD3.TheoremZ
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.DeltaPrime
import LeanEhpD3.ZoneBound

/-!
# Geometric bridge — `ℓ(E)` by coarea, `L = G + D` (`proof_d3_en.md` Parts II–IV)

**Length of a lemniscate.** Lemma 1 of Part II: if `E = {|p|=1}` has finitely
many critical points, then

`ℓ(E) = ∫₀^{2π} ∑_{p(z)=e^{iψ}} 1/|p'(z)| dψ`.

This is the definition of `ellCurve` / `ellCubic` used below (the Euclidean
length of the algebraic curve, via coarea / change of argument).

**Chart majorant.** The retained analytic chain bounds that length by
`G + Dchart`, with `G = L₀ − Δ_G` (Theorem Δ) and `Dchart` the Prop. 3
Φ-chart majorant of the defect.  The comparison `Dchart < Δ_G` is proved
in Lean.  The working length `ell` **is** the Lemma 1 coarea (`ellCoarea`).
`L₀` is the coarea of `z³−1`.  The inequality `ell ≤ G + Dchart` is
`Coarea.coarea_le_bound`.
-/

namespace LeanEhpD3.Geometric

open Real Complex Polynomial MeasureTheory intervalIntegral
open LeanEhpD3.TheoremZ LeanEhpD3.DeltaRoute1

/-! ## Length split `L = G + D` -/

/-- Hypergeometric term `G = H(κ) = 2π ₂F₁(⅓,⅓;1;1-4κ²)` (Theorems 3–4). -/
noncomputable def G (κ : ℝ) : ℝ :=
  2 * π * ₂F₁ ((1 : ℝ) / 3) ((1 : ℝ) / 3) (1 : ℝ) (1 - 4 * κ ^ 2)

/-- Length of the critical-on-`E` lemniscate, Theorem 4 form `L = G + D`. -/
noncomputable def L (Gval Dval : ℝ) : ℝ := Gval + Dval

theorem split (Gval Dval : ℝ) : L Gval Dval = Gval + Dval := rfl

/-- Chart defect of Proposition 3: `D ≤ (2/3) I κ^{1/3}`. -/
noncomputable def Dchart (κ I : ℝ) : ℝ :=
  (2 / 3) * I * κ ^ ((1 : ℝ) / 3)

/-- `L < L₀` as soon as `D < Δ_G` and `Δ_G = L₀ - G`. -/
theorem length_lt_of_defect {Gval Dval L0 ΔG : ℝ}
    (hL0 : Gval + ΔG = L0) (hD : Dval < ΔG) :
    L Gval Dval < L0 := by
  simp only [L]
  linarith

/-! ## Algebraic content of Proposition 3 -/

/-- `I < (3/2) Δ_G / κ^{1/3}` implies `Dchart < Δ_G`. -/
theorem prop3_comparison {I ΔG κ : ℝ} (hκ : 0 < κ)
    (hstar : I < (3 / 2) * ΔG / κ ^ ((1 : ℝ) / 3)) :
    Dchart κ I < ΔG := by
  have hpos : 0 < κ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hκ _
  have hmul : I * κ ^ ((1 : ℝ) / 3) < (3 / 2) * ΔG :=
    (lt_div_iff₀ hpos).mp hstar
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  have hscale :
      (2 / 3) * (I * κ ^ ((1 : ℝ) / 3)) < (2 / 3) * ((3 / 2) * ΔG) :=
    mul_lt_mul_of_pos_left hmul h23
  have hsimp : (2 / 3) * ((3 / 2) * ΔG) = ΔG := by ring
  have hleft : (2 / 3) * (I * κ ^ ((1 : ℝ) / 3)) = Dchart κ I := by
    simp only [Dchart]; ring
  rwa [hleft, hsimp] at hscale

/-- Cardano identity: `κ^{1/3} = (ε(1-ε))^{1/6}`. -/
theorem kappa_cbrt_eq (p : RealNorm) :
    p.κ ^ ((1 : ℝ) / 3) = kappaCbrt p.ε := by
  have hκ : 0 ≤ p.κ := p.hκ
  have hsq : p.κ ^ 2 = p.ε * (1 - p.ε) := p.kappa_sq
  have hpow : (p.κ ^ 2) ^ ((1 : ℝ) / 6) = p.κ ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast p.κ 2, ← Real.rpow_mul hκ]
    norm_num
  rw [← hpow, hsq]
  rfl

/-- From the master gap `I < thr`, the chart defect is strictly below `Δ_G`. -/
theorem dchart_lt_DeltaG {p : RealNorm} {I M : ℝ} (hpκ : 0 < p.κ)
    (hgap : I < thr p.ε M) :
    Dchart p.κ I < DeltaG p.ε M := by
  have hstar : I < (3 / 2) * DeltaG p.ε M / p.κ ^ ((1 : ℝ) / 3) := by
    simp only [thr] at hgap
    rwa [← kappa_cbrt_eq p] at hgap
  exact prop3_comparison hpκ hstar

/-! ## Coarea length (Part II, Lemma 1) -/

/-- Model polynomial `z³ − 1`. -/
noncomputable def z3sub1 : ℂ[X] :=
  X ^ 3 + C (-1 : ℂ)

/-- Fiber sum of Lemma 1: `∑_{p(z)=e^{iψ}} 1/|p'(z)|`. -/
noncomputable def fiberSum (p : ℂ[X]) (ψ : ℝ) : ℝ :=
  ((p - C (Complex.exp ((ψ : ℂ) * Complex.I))).roots.map fun z : ℂ =>
      (Complex.abs (eval z (derivative p)))⁻¹).sum

/-- Coarea length of `{|p|=1}` (Part II, Lemma 1). -/
noncomputable def ellCurve (p : ℂ[X]) : ℝ :=
  ∫ ψ in (0 : ℝ)..(2 * Real.pi), fiberSum p ψ

/-! ## Closed form of `L₀` and Theorem Δ splitting -/

/-- `L₀ = ℓ(E(z³−1))`, the coarea of the trifolium.  The classical
closed form `3 Γ(1/3)³ / (2π)` is recorded as `L0gamma`. -/
noncomputable def L0 : ℝ :=
  ellCurve z3sub1

/-- Gauss–hypergeometric expression for `L₀` (Theorem 3). -/
noncomputable def L0gamma : ℝ :=
  3 * Real.Gamma ((1 : ℝ) / 3) ^ 3 / (2 * π)

/-- Theorem Δ: `G(ε) = L₀ − Δ_G(ε, M(ε))`. -/
noncomputable def Gof (ε : ℝ) : ℝ :=
  L0 - DeltaG ε (LeanEhpD3.DeltaPrime.Mfun ε)

/-- Theorem Δ read as `Δ_G = L₀ − G`. -/
theorem DeltaG_eq_L0_sub_G (ε : ℝ) :
    DeltaG ε (LeanEhpD3.DeltaPrime.Mfun ε) = L0 - Gof ε := by
  simp only [Gof]
  ring

theorem Gof_add_DeltaG (ε : ℝ) :
    Gof ε + DeltaG ε (LeanEhpD3.DeltaPrime.Mfun ε) = L0 := by
  simp only [Gof]
  ring

/-- Prop. 3 defect of a Cardano cubic: the Φ-chart majorant. -/
noncomputable def D (p : RealNorm) (hε : 0 < p.ε) : ℝ :=
  Dchart p.κ (LeanEhpD3.ZoneBound.Iover p hε)

theorem D_eq_Dchart (p : RealNorm) (hε : 0 < p.ε) :
    D p hε = Dchart p.κ (LeanEhpD3.ZoneBound.Iover p hε) :=
  rfl

/-- Chart majorant `G + D` of Proposition 3.  This is *not* the coarea length;
it is the explicit upper bound used to close `ℓ < L₀`. -/
noncomputable def ellBound (p : RealNorm) (hε : 0 < p.ε) : ℝ :=
  Gof p.ε + D p hε

theorem ellBound_eq_G_add_D (p : RealNorm) (hε : 0 < p.ε) :
    ellBound p hε = Gof p.ε + D p hε :=
  rfl

theorem ellBound_eq_L (p : RealNorm) (hε : 0 < p.ε) :
    ellBound p hε = L (Gof p.ε) (D p hε) :=
  rfl

/-- `κ = 0` (the polynomial `z³−1`) forces `ε = 0`. -/
theorem eps_eq_zero_of_kappa_eq_zero (p : RealNorm) (h : p.κ = 0) : p.ε = 0 := by
  have hβ : p.β₀ = 1 := by
    rw [p.hβ, h]
    norm_num
  simp only [p.hε, hβ]
  ring

/-- Chart majorant including the equality case `κ = 0`, where the bound is `L₀`. -/
noncomputable def ellBoundFamily (p : RealNorm) : ℝ :=
  if h : 0 < p.ε then ellBound p h else L0

theorem ellBoundFamily_eq_bound (p : RealNorm) (hε : 0 < p.ε) :
    ellBoundFamily p = ellBound p hε :=
  dif_pos hε

theorem ellBoundFamily_eq_L0_of_not_eps_pos (p : RealNorm) (hε : ¬ 0 < p.ε) :
    ellBoundFamily p = L0 :=
  dif_neg hε

theorem ellBoundFamily_eq_L0_of_kappa_eq_zero (p : RealNorm) (hκ : p.κ = 0) :
    ellBoundFamily p = L0 :=
  ellBoundFamily_eq_L0_of_not_eps_pos p (by simp [eps_eq_zero_of_kappa_eq_zero p hκ])

/-- From the master gap, the chart majorant is strictly below `L₀`. -/
theorem ellBound_lt_L0_of_gap {p : RealNorm} (hpκ : 0 < p.κ)
    (hgap : LeanEhpD3.ZoneBound.Iover p (p.eps_pos_of_kappa_pos hpκ) <
      thr p.ε (LeanEhpD3.DeltaPrime.Mfun p.ε)) :
    ellBound p (p.eps_pos_of_kappa_pos hpκ) < L0 := by
  have hD := dchart_lt_DeltaG hpκ hgap
  have hsplit := Gof_add_DeltaG p.ε
  simp only [ellBound, D] at *
  linarith

/-! ## Coarea length (Part II, Lemma 1) -/

/-- A general monic cubic `z³ + a z² + b z + c`. -/
structure MonicCubic where
  a : ℝ
  b : ℝ
  c : ℝ

open Polynomial
noncomputable def MonicCubic.toPoly (p : MonicCubic) : ℂ[X] :=
  X ^ 3 + C (p.a : ℂ) * X ^ 2 + C (p.b : ℂ) * X + C (p.c : ℂ)

/-- Linear coefficient `A = 3 κ^{2/3}` of the real Cardano branch. -/
noncomputable def cardanoA (p : RealNorm) : ℝ :=
  3 * p.κ ^ ((2 : ℝ) / 3)

/-- Cardano polynomial `z³ + A z − β₀` of Part III. -/
noncomputable def cardanoPoly (p : RealNorm) : ℂ[X] :=
  X ^ 3 + C (cardanoA p : ℂ) * X + C ((-p.β₀ : ℝ) : ℂ)

theorem cardanoA_of_kappa_zero {p : RealNorm} (h : p.κ = 0) : cardanoA p = 0 := by
  simp only [cardanoA, h]
  have : (0 : ℝ) ^ ((2 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
  simp [this]

/-- The equality case `κ = 0` is the polynomial `z³ − 1`. -/
theorem cardanoPoly_of_kappa_zero {p : RealNorm} (h : p.κ = 0) :
    cardanoPoly p = X ^ 3 + C (-1 : ℂ) := by
  have hA : cardanoA p = 0 := cardanoA_of_kappa_zero h
  have hβ : p.β₀ = 1 := by
    rw [p.hβ, h]
    norm_num
  simp only [cardanoPoly, hA, hβ]
  simp

/-- Euclidean length of the lemniscate of a general monic cubic. -/
noncomputable def ellCubic (p : MonicCubic) : ℝ :=
  ellCurve p.toPoly

/-- Lemma 1 coarea of a Cardano cubic (fibre integral). -/
noncomputable def ellCoarea (p : RealNorm) : ℝ :=
  ellCurve (cardanoPoly p)

/-- Working length of a Cardano cubic: the Lemma 1 coarea of `{|p|=1}`. -/
noncomputable def ell (p : RealNorm) : ℝ :=
  ellCoarea p

theorem ell_eq_ellCoarea (p : RealNorm) : ell p = ellCoarea p :=
  rfl

theorem ell_eq_L0_of_kappa_eq_zero (p : RealNorm) (hκ : p.κ = 0) :
    ell p = L0 := by
  simp only [ell, ellCoarea, L0]
  rw [cardanoPoly_of_kappa_zero hκ]
  rfl

end LeanEhpD3.Geometric
