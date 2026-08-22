import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.Bounds

/-!
# Cardano radius bounds (algebraic layer of Theorem D)

From `proof_d3_en.md` §5 / Part V:
* `p₃(g) ≥ 1/2`
* `|P|³ ≥ 1/2` ⇒ `|P|² ≥ 2^{-2/3}`
* with `g ≤ ξ ≤ p₃^{2/3}` and `ξ ≥ 2^{-2/3}`, one gets `a̲ ≤ ξ + g²/ξ ≤ ā`
-/

namespace LeanEhpD3.CardanoBounds

open Real LeanEhpD3.TheoremDBounds

/-- `p₃(g) ≥ 1/2` for `g ≥ 0`. -/
theorem p3_ge_half {g : ℝ} (_hg : 0 ≤ g) : (1 : ℝ) / 2 ≤ p3 g := by
  simp only [p3]
  have : 0 ≤ √(1 + 4 * g ^ 3) := sqrt_nonneg _
  linarith

/-- `(1/2)^{2/3} = 2^{-2/3}`. -/
theorem half_rpow_eq_two_neg : ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  have h : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := by norm_num
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [h, ← Real.rpow_neg_one, ← Real.rpow_mul h2]
  congr 1
  ring

/-- From `ξ^{3/2} ≥ 1/2` one gets `ξ ≥ 2^{-2/3}` (`ξ = |P|²`). -/
theorem absP_sq_ge_two_pow {ξ : ℝ} (hξ : 0 ≤ ξ)
    (h : (1 : ℝ) / 2 ≤ ξ ^ ((3 : ℝ) / 2)) :
    (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ ξ := by
  have hle :
      ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (ξ ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by norm_num) h (by norm_num)
  have hrhs : (ξ ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = ξ := by
    rw [← Real.rpow_mul hξ]
    norm_num
  rwa [hrhs, half_rpow_eq_two_neg] at hle

/-- From `t ≥ 1/2` one gets `t^{2/3} ≥ 2^{-2/3}` (`t = |P|³`). -/
theorem cube_half_implies_sq_bound {t : ℝ} (_ht : 0 ≤ t) (h : (1 : ℝ) / 2 ≤ t) :
    (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ t ^ ((2 : ℝ) / 3) := by
  have := Real.rpow_le_rpow (by norm_num) h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rwa [← half_rpow_eq_two_neg]

/-- If `ξ = |P|²` satisfies `g ≤ ξ ≤ p₃^{2/3}` and `ξ ≥ 2^{-2/3}` then
`a̲ ≤ ξ + g²/ξ ≤ ā`. -/
theorem a_between_under_bar {g ξ : ℝ} (hg : 0 ≤ g) (hξ : 0 < ξ)
    (hge : g ≤ ξ) (hle : ξ ≤ p3 g ^ ((2 : ℝ) / 3))
    (hhalf : (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ ξ) :
    aUnder g ≤ ξ + g ^ 2 / ξ ∧ ξ + g ^ 2 / ξ ≤ aBar g := by
  have ⟨h2g, hbar⟩ := a_bounds_of_xi hg hξ hge hle
  refine ⟨?_, hbar⟩
  simp only [aUnder]
  apply max_le
  · have : 0 ≤ g ^ 2 / ξ := by positivity
    linarith
  · exact h2g

/-- Package: hypotheses of Theorem D radius bounds. -/
structure RadiusHyp (g ξ : ℝ) : Prop where
  g_nonneg : 0 ≤ g
  xi_pos : 0 < ξ
  xi_ge_g : g ≤ ξ
  xi_le_p3 : ξ ≤ p3 g ^ ((2 : ℝ) / 3)
  xi_ge_halfpow : (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ ξ

theorem of_RadiusHyp {g ξ : ℝ} (h : RadiusHyp g ξ) :
    aUnder g ≤ ξ + g ^ 2 / ξ ∧ ξ + g ^ 2 / ξ ≤ aBar g :=
  a_between_under_bar h.g_nonneg h.xi_pos h.xi_ge_g h.xi_le_p3 h.xi_ge_halfpow

/-! ## Lemma R as a real inequality -/

/-- Cleared polynomial of Lemma R is nonnegative on `[0,4]`. -/
theorem lemma_R_poly_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    0 ≤ (1 + (5 / 4) * u) ^ 2 - (1 + u) ^ 3 * (1 - u / 4) ^ 2 := by
  have hid :
      (1 + (5 / 4) * u) ^ 2 - (1 + u) ^ 3 * (1 - u / 4) ^ 2
        = (u ^ 3 / 16) * (5 + 5 * u - u ^ 2) := by
    ring
  rw [hid]
  have h1 : 0 ≤ u ^ 3 / 16 := by positivity
  have h2 : 0 ≤ 5 + 5 * u - u ^ 2 := by
    nlinarith [sq_nonneg (u - 5 / 2), hu0, hu4]
  exact mul_nonneg h1 h2

/-- From the squared inequality, take square roots (both sides ≥ 0). -/
theorem lemma_R_sqrt_step {u : ℝ} (hu0 : 0 ≤ u) (hlt : u < 4)
    (hsq : (1 + u) ^ 3 * (1 - u / 4) ^ 2 ≤ (1 + (5 / 4) * u) ^ 2) :
    (1 + u) ^ ((3 : ℝ) / 2) * (1 - u / 4) ≤ 1 + (5 / 4) * u := by
  have hu1 : 0 ≤ 1 + u := by linarith
  have hpos : 0 < 1 - u / 4 := by linarith
  have hden : 0 ≤ 1 + (5 / 4) * u := by positivity
  have hx : 0 ≤ (1 + u) ^ 3 := by positivity
  have hB : 0 ≤ 1 - u / 4 := le_of_lt hpos
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [sqrt_mul hx, sqrt_sq hB, sqrt_sq hden] at hsqrt
  have hrew : √((1 + u) ^ 3) = (1 + u) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu1]
    norm_num
  rwa [hrew] at hsqrt

/-- Lemma R: `1 − (1+u)^{-3/2} ≤ (3u/2) / (1 + 5u/4)` for `0 ≤ u ≤ 4`. -/
theorem lemma_R {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    1 - (1 + u) ^ (-((3 : ℝ) / 2)) ≤ ((3 : ℝ) / 2 * u) / (1 + (5 / 4) * u) := by
  have hu1 : 0 ≤ 1 + u := by linarith
  have hden : 0 < 1 + (5 / 4) * u := by positivity
  by_cases hlt : u < 4
  · have hpos : 0 < 1 - u / 4 := by linarith
    have hsq : (1 + u) ^ 3 * (1 - u / 4) ^ 2 ≤ (1 + (5 / 4) * u) ^ 2 := by
      linarith [lemma_R_poly_nonneg hu0 hu4]
    have hside := lemma_R_sqrt_step hu0 hlt hsq
    have hquot :
        (1 + u) ^ ((3 : ℝ) / 2) ≤ (1 + (5 / 4) * u) / (1 - u / 4) :=
      (le_div_iff₀ hpos).mpr (by nlinarith [hside])
    have hL : 0 < (1 + u) ^ ((3 : ℝ) / 2) := by positivity
    have hR : 0 < (1 + (5 / 4) * u) / (1 - u / 4) := by positivity
    have hinv0 := inv_anti₀ hL hquot
    have hinv :
        (1 - u / 4) / (1 + (5 / 4) * u) ≤ (1 + u) ^ (-((3 : ℝ) / 2)) := by
      convert hinv0 using 1
      · field_simp [ne_of_gt hden, ne_of_gt hpos]
      · rw [← Real.rpow_neg hu1]
    have hrhs :
        1 - (1 - u / 4) / (1 + (5 / 4) * u)
          = ((3 : ℝ) / 2 * u) / (1 + (5 / 4) * u) := by
      field_simp [ne_of_gt hden]
      ring
    have : 1 - (1 + u) ^ (-((3 : ℝ) / 2))
        ≤ 1 - (1 - u / 4) / (1 + (5 / 4) * u) := by
      linarith [hinv]
    rwa [hrhs] at this
  · have hu : u = 4 := le_antisymm hu4 (le_of_not_gt hlt)
    subst hu
    have hrhs : ((3 : ℝ) / 2 * 4) / (1 + (5 / 4) * 4) = 1 := by norm_num
    rw [hrhs]
    have h5 : (1 + (4 : ℝ)) ^ (-((3 : ℝ) / 2)) = (5 : ℝ) ^ (-((3 : ℝ) / 2)) := by
      norm_num
    rw [h5]
    have : 0 ≤ (5 : ℝ) ^ (-((3 : ℝ) / 2)) := by positivity
    linarith

end LeanEhpD3.CardanoBounds
