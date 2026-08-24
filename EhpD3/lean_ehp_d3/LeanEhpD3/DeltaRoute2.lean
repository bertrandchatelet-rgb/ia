import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.GammaBeta

/-!
# Route 2 — chord bound (`proof_d3_en.md` Part VI §4 / §6)

Sorry-free fragment for the Route-2 threshold comparison:

* algebraic chord polynomial identity;
* definitions `μ`, `Λ♯`, `gapFlat`, `Δ_G♭`, `thr₂`;
* `κ^{1/3} ≤ 2^{-1/3}` on `[1/5,1/2]`;
* `gap ≥ 41/25 ⇒ 19/5 < thr₂` (uniform minorant).

Next layers: full chord inequality from the derivative test; `Λ ≤ Λ♯`;
widen `DomainReductionD3.window`. The cut `gapFlat B16 (1/5) ≥ 41/25` is in
`DeltaRoute2Gap.lean`.
-/

namespace LeanEhpD3.DeltaRoute2

open Real LeanEhpD3.BetaBound LeanEhpD3.DeltaRoute1 LeanEhpD3.GammaBeta

/-- Route-2 incomplete-Beta anchor, imported from `GammaBeta`. -/
noncomputable abbrev B16 : ℝ := LeanEhpD3.GammaBeta.B16

theorem B16_ge : (727 : ℝ) / 100 ≤ B16 :=
  LeanEhpD3.GammaBeta.B16_ge

/-! ## Definitions -/

/-- `μ(a) = ((1-a)^{-1/2} - 1 - a/2) / a²`. -/
noncomputable def mu (a : ℝ) : ℝ :=
  ((1 - a) ^ (-(1 : ℝ) / 2) - 1 - a / 2) / a ^ 2

/-- `1 - 5t² + 5t³ - t⁵ = (1-t)³(t² + 3t + 1)`. -/
theorem chord_poly_factor (t : ℝ) :
    (1 : ℝ) - 5 * t ^ 2 + 5 * t ^ 3 - t ^ 5 =
      (1 - t) ^ 3 * (t ^ 2 + 3 * t + 1) := by
  ring

theorem chord_poly_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (0 : ℝ) ≤ 1 - 5 * t ^ 2 + 5 * t ^ 3 - t ^ 5 := by
  rw [chord_poly_factor]
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith
  have h2 : (0 : ℝ) ≤ t ^ 2 + 3 * t + 1 := by nlinarith
  exact mul_nonneg (pow_nonneg h1 3) h2

/-- Cleared differential test for `u(y)/y²` increasing (`t = √(1-y)`). -/
theorem chord_deriv_test {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (0 : ℝ) ≤
      (1 - t ^ 2) * ((t ^ 3)⁻¹ - 1) - 4 * t⁻¹ + 6 - 2 * t ^ 2 := by
  have hpoly := chord_poly_nonneg ht0.le ht1
  have ht3pos : (0 : ℝ) < t ^ 3 := pow_pos ht0 3
  have hclear :
      t ^ 3 * ((1 - t ^ 2) * ((t ^ 3)⁻¹ - 1) - 4 * t⁻¹ + 6 - 2 * t ^ 2) =
        1 - 5 * t ^ 2 + 5 * t ^ 3 - t ^ 5 := by
    field_simp [ht0.ne', ht3pos.ne']
    ring
  have hmul :
      (0 : ℝ) ≤
        t ^ 3 * ((1 - t ^ 2) * ((t ^ 3)⁻¹ - 1) - 4 * t⁻¹ + 6 - 2 * t ^ 2) := by
    rw [hclear]; exact hpoly
  exact (mul_nonneg_iff_of_pos_left ht3pos).mp hmul

noncomputable def Beta32 : ℝ := (3 : ℝ) / 7 * Beta
noncomputable def Beta52 : ℝ := (27 : ℝ) / 91 * Beta

noncomputable def LambdaSharp (a : ℝ) : ℝ :=
  a ^ ((1 : ℝ) / 6) * Beta +
    (1 / 2) * a ^ ((7 : ℝ) / 6) * Beta32 +
    mu a * a ^ ((13 : ℝ) / 6) * Beta52

noncomputable def gapFlat (B0 ε : ℝ) : ℝ :=
  B0 - LambdaSharp ε - LambdaSharp (1 - ε)

noncomputable def DeltaGFlat (B0 ε : ℝ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 3) * gapFlat B0 ε

noncomputable def thr2 (ε ΔG : ℝ) : ℝ :=
  (3 / 2) * ΔG / kappaCbrt ε

/-! ## Uniform comparison -/

theorem eps_prod_le_quarter {ε : ℝ} (_hε0 : (1 : ℝ) / 5 ≤ ε) (_hε1 : ε ≤ 1 / 2) :
    ε * (1 - ε) ≤ (1 : ℝ) / 4 := by
  have : ε * (1 - ε) - 1 / 4 = -(ε - 1 / 2) ^ 2 := by ring
  linarith [sq_nonneg (ε - 1 / 2)]

theorem four_rpow_eq_two_neg :
    ((1 : ℝ) / 4) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
  have h2 : (1 : ℝ) / 4 = (2 : ℝ) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by
      rw [← Real.rpow_natCast]; rfl]
    norm_num
  rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem kappaCbrt_le_half_cbrt {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε)
    (hε1 : ε ≤ 1 / 2) :
    kappaCbrt ε ≤ (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
  have hprod := eps_prod_le_quarter hε0 hε1
  have hnonneg : (0 : ℝ) ≤ ε * (1 - ε) :=
    mul_nonneg (by linarith) (by linarith)
  have hpow :
      (ε * (1 - ε)) ^ ((1 : ℝ) / 6) ≤ ((1 : ℝ) / 4) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow hnonneg hprod (by norm_num)
  calc kappaCbrt ε
      = (ε * (1 - ε)) ^ ((1 : ℝ) / 6) := rfl
    _ ≤ ((1 : ℝ) / 4) ^ ((1 : ℝ) / 6) := hpow
    _ = (2 : ℝ) ^ (-((1 : ℝ) / 3)) := four_rpow_eq_two_neg

theorem two_pow_two_thirds_ge :
    ((1259 : ℝ) / 1000) ^ 2 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have h2 := two_cbrt_ge
  have h22 : ((1259 : ℝ) / 1000) ^ 2 ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h2 2
  have h23 :
      ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rwa [h23] at h22

theorem uniform_gap_beats_U {gap : ℝ} (hg : (41 : ℝ) / 25 ≤ gap) :
    (19 : ℝ) / 5 < (3 / 2) * (2 : ℝ) ^ ((2 : ℝ) / 3) * gap := by
  have h2b := two_pow_two_thirds_ge
  have hnum :
      (19 : ℝ) / 5 < (3 / 2) * ((1259 : ℝ) / 1000) ^ 2 * ((41 : ℝ) / 25) := by
    norm_num
  nlinarith [h2b, hg, hnum]

theorem two_cbrt_div_neg :
    (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring_nf

theorem rpow_neg_one_third :
    (2 : ℝ) ^ (-((1 : ℝ) / 3)) = ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ :=
  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) _

/--
On `ε ∈ [1/5,1/2]`, if `gap ≥ 41/25` and `ΔG ≥ 2^{1/3}·gap`, then
`19/5 < thr₂(ε,ΔG)`.
-/
theorem thr2_gt_nineteen_fifths {ε ΔG gap : ℝ}
    (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hgap : (41 : ℝ) / 25 ≤ gap)
    (hΔ : (2 : ℝ) ^ ((1 : ℝ) / 3) * gap ≤ ΔG) :
    (19 : ℝ) / 5 < thr2 ε ΔG := by
  have hκ := kappaCbrt_le_half_cbrt hε0 hε1
  have hκpos : (0 : ℝ) < kappaCbrt ε := by
    have : (0 : ℝ) < ε * (1 - ε) := mul_pos (by linarith) (by linarith)
    exact Real.rpow_pos_of_pos this _
  have hunif := uniform_gap_beats_U hgap
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by norm_num) _
  -- `κ ≤ 2^{-1/3} = 1/2^{1/3}` ⇒ `κ · 2^{1/3} ≤ 1`
  have hκbound : kappaCbrt ε * (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 := by
    have hκ' : kappaCbrt ε ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      calc kappaCbrt ε
          ≤ (2 : ℝ) ^ (-((1 : ℝ) / 3)) := hκ
        _ = ((2 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := rpow_neg_one_third
    have := mul_le_mul_of_nonneg_right hκ' h2pos.le
    rwa [inv_mul_cancel₀ h2pos.ne'] at this
  have hΔ0 : (0 : ℝ) ≤ ΔG := by
    nlinarith [h2pos.le, hgap]
  -- `(3/2) 2^{2/3} gap = (3/2) 2^{1/3} gap · 2^{1/3} ≤ (3/2) ΔG · 2^{1/3}`
  -- `≤ (3/2) ΔG / κ = thr2` because `2^{1/3} ≤ 1/κ`
  have hleft :
      (3 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) * gap ≤
        (3 / 2) * ΔG * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    have : (3 / 2 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) * gap =
        (3 / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * gap) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← two_cbrt_div_neg]; ring
    rw [this]
    nlinarith
  have hright :
      (3 / 2 : ℝ) * ΔG * (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ thr2 ε ΔG := by
    unfold thr2
    rw [le_div_iff₀ hκpos]
    nlinarith [hκbound, hΔ0]
  exact lt_of_lt_of_le hunif (le_trans hleft hright)

structure Route2 where
  ε : ℝ
  ΔG : ℝ
  gap : ℝ
  hε0 : (1 : ℝ) / 5 ≤ ε
  hε1 : ε ≤ 1 / 2
  hgap : (41 : ℝ) / 25 ≤ gap
  hΔ : (2 : ℝ) ^ ((1 : ℝ) / 3) * gap ≤ ΔG

theorem Route2.gap_lt_thr (r : Route2) : (19 : ℝ) / 5 < thr2 r.ε r.ΔG :=
  thr2_gt_nineteen_fifths r.hε0 r.hε1 r.hgap r.hΔ

theorem seuil2_gt_U (r : Route2) : (19 : ℝ) / 5 < thr2 r.ε r.ΔG :=
  r.gap_lt_thr

end LeanEhpD3.DeltaRoute2
