import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LeanEhpD3.IntegerBounds

/-!
# Rational bounds on radicals (Part VII §4.1 of `proof_d3_en.md`)

Each comparison is an integer inequality (raise to an integer power).
-/

namespace LeanEhpD3.Constants

open Real LeanEhpD3.IntegerBounds

/-- `3^{-1/3} < 3/4` because `(3/4)³ = 27/64 > 1/3`. -/
theorem three_neg_third_lt_three_quarters :
    (3 : ℝ) ^ (-((1 : ℝ) / 3)) < (3 : ℝ) / 4 := by
  have hcube : ((3 : ℝ) / 4) ^ 3 > (1 : ℝ) / 3 := by norm_num
  have hl : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 3 := by
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
    simp [Real.rpow_neg h3, Real.rpow_one]
  have : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 < ((3 : ℝ) / 4) ^ 3 := by
    rwa [hl]
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) this

/-- On `(0, 3/4]`, `(4/3) g³ ≤ g²`. -/
theorem four_thirds_g_cube_le_g_sq {g : ℝ} (_hg0 : 0 < g) (hg : g ≤ (3 : ℝ) / 4) :
    (4 : ℝ) / 3 * g ^ 3 ≤ g ^ 2 := by
  have : (4 : ℝ) / 3 * g ≤ 1 := by nlinarith [hg]
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg _
  calc
    (4 : ℝ) / 3 * g ^ 3 = ((4 : ℝ) / 3 * g) * g ^ 2 := by ring
    _ ≤ 1 * g ^ 2 := mul_le_mul_of_nonneg_right this hg2
    _ = g ^ 2 := one_mul _

/-- `2^{1/3} > 1`. -/
theorem two_cbrt_gt_one : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hR : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2]
    norm_num
  have : (1 : ℝ) ^ 3 < ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [one_pow, hR]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) this

/-- Re-export V3 integer certificate. -/
theorem v3_Z_int : (9328657578 : Nat) < 9375000000 := v3_int_lt

/-- Re-export V2 integer certificate. -/
theorem v2_F_int : (69696 : Nat) > 68694 := v2_int_gt

/-- `3^{-1/3}` integer bound from the paper. -/
theorem three_cbrt_bound_int : (693362 : Nat) ^ 3 > 10 ^ 18 / 3 := three_cbrt_int

end LeanEhpD3.Constants
