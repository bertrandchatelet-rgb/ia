import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Beta constant `B(1/2, 2/3)` (`proof_d3_en.md` Part VII §3)

The lower bound for the gain `Δ_G` of Part VII is stated through

`Δ_G ≥ 2^{1/3} [ B(1/2,2/3) ε^{1/6} − 1.41 ε ]`,  `B(1/2,2/3) = ∫₀¹ x^{-1/2}(1-x)^{-1/3} dx`.

This file **certifies the constant itself** inside Lean:

* the improper integral is shown to converge (both endpoints are singular; the
  right endpoint is handled by the reflection `x ↦ 1 - x`);
* it is split at `1/2` into `I₁ = ∫₀^{1/2} x^{-1/2}(1-x)^{-1/3}` and, after
  reflection, `I₂ = ∫₀^{1/2} y^{-1/3}(1-y)^{-1/2}`;
* each half is minorized by an explicit polynomial multiple of the integrable
  singular factor, the polynomial bounds being *algebraic identities*:
  `(1-x)(1 + x/3 + 2x²/9)³ ≤ 1` and `(1-y)(1 + y/2 + 3y²/8)² ≤ 1`;
* the two elementary integrals are evaluated exactly, giving

  `B(1/2,2/3) ≥ 2.57`  (true value `2.58710…`).

That bound is comfortably enough to close the Route-1 threshold of Part VII,
see `LeanEhpD3.DeltaRoute1`.
-/

namespace LeanEhpD3.BetaBound

open Real MeasureTheory Set intervalIntegral

/-! ## The integrand and its reflection -/

/-- `x ↦ x^{-1/2}(1-x)^{-1/3}`. -/
noncomputable def betaFun (x : ℝ) : ℝ := x ^ (-(1 : ℝ) / 2) * (1 - x) ^ (-(1 : ℝ) / 3)

/-- `y ↦ y^{-1/3}(1-y)^{-1/2}`, the reflection `y = 1 - x` of `betaFun`. -/
noncomputable def betaFunRefl (y : ℝ) : ℝ := y ^ (-(1 : ℝ) / 3) * (1 - y) ^ (-(1 : ℝ) / 2)

/-- `B(1/2,2/3) = ∫₀¹ x^{-1/2}(1-x)^{-1/3} dx`. -/
noncomputable def Beta : ℝ := ∫ x in (0 : ℝ)..1, betaFun x

theorem reflect_betaFunRefl : (fun x : ℝ => betaFunRefl (1 - x)) = betaFun := by
  funext x
  simp only [betaFun, betaFunRefl]
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  ring

/-! ## Convergence -/

theorem cont_one_sub_neg_third :
    ContinuousOn (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 3)) (uIcc (0 : ℝ) (1 / 2)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (by have : x ≤ (1 : ℝ) / 2 := hx.2; intro h; linarith [sub_eq_zero.mp h])

theorem cont_one_sub_neg_half :
    ContinuousOn (fun y : ℝ => (1 - y) ^ (-(1 : ℝ) / 2)) (uIcc (0 : ℝ) (1 / 2)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (by have : x ≤ (1 : ℝ) / 2 := hx.2; intro h; linarith [sub_eq_zero.mp h])

theorem intble_left : IntervalIntegrable betaFun volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).mul_continuousOn cont_one_sub_neg_third

theorem intble_refl : IntervalIntegrable betaFunRefl volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)).mul_continuousOn cont_one_sub_neg_half

theorem intble_right : IntervalIntegrable betaFun volume (1 / 2) 1 := by
  have h : IntervalIntegrable (fun x : ℝ => betaFunRefl (1 - x)) volume (1 - 0) (1 - 1 / 2) :=
    intble_refl.comp_sub_left 1
  rw [reflect_betaFunRefl] at h
  have h' : IntervalIntegrable betaFun volume 1 (1 / 2) := by
    have e0 : (1 : ℝ) - 0 = 1 := by norm_num
    have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [e0, e1] at h
  exact h'.symm

theorem intble : IntervalIntegrable betaFun volume 0 1 :=
  intble_left.trans intble_right

/-! ## Splitting and reflecting -/

theorem beta_split :
    Beta = (∫ x in (0 : ℝ)..(1 / 2), betaFun x) + ∫ x in (1 / 2 : ℝ)..1, betaFun x :=
  (intervalIntegral.integral_add_adjacent_intervals intble_left intble_right).symm

theorem beta_right_eq :
    (∫ x in (1 / 2 : ℝ)..1, betaFun x) = ∫ y in (0 : ℝ)..(1 / 2), betaFunRefl y := by
  have h : (∫ x in (1 / 2 : ℝ)..1, betaFunRefl (1 - x))
      = ∫ x in ((1 : ℝ) - 1)..((1 : ℝ) - 1 / 2), betaFunRefl x :=
    intervalIntegral.integral_comp_sub_left betaFunRefl 1
  rw [reflect_betaFunRefl] at h
  norm_num at h
  exact h

/-! ## Polynomial minorants (algebraic identities) -/

/-- Cubic clearing identity behind `1 + x/3 + 2x²/9 ≤ (1-x)^{-1/3}`. -/
theorem cube_identity (x : ℝ) :
    (1 + x / 3 + (2 / 9) * x ^ 2) ^ 3 * (1 - x)
      = 1 - (14 / 27) * x ^ 3 - (7 / 27) * x ^ 4 - (14 / 81) * x ^ 5
        - (28 / 729) * x ^ 6 - (8 / 729) * x ^ 7 := by
  ring

/-- Square clearing identity behind `1 + y/2 + 3y²/8 ≤ (1-y)^{-1/2}`. -/
theorem square_identity (y : ℝ) :
    (1 + y / 2 + (3 / 8) * y ^ 2) ^ 2 * (1 - y)
      = 1 - (5 / 8) * y ^ 3 - (15 / 64) * y ^ 4 - (9 / 64) * y ^ 5 := by
  ring

theorem poly1_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    1 + x / 3 + (2 / 9) * x ^ 2 ≤ (1 - x) ^ (-(1 : ℝ) / 3) := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  set c := (1 - x) ^ ((1 : ℝ) / 3) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h1x _
  have hc3 : c ^ 3 = 1 - x := by
    rw [hc, ← Real.rpow_natCast ((1 - x) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul h1x.le]
    norm_num
  have hinv : (1 - x) ^ (-(1 : ℝ) / 3) = c⁻¹ := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1x.le, hc]
  rw [hinv, inv_eq_one_div, le_div_iff₀ hc0]
  have hP0 : (0 : ℝ) ≤ 1 + x / 3 + (2 / 9) * x ^ 2 := by positivity
  have hcube : ((1 + x / 3 + (2 / 9) * x ^ 2) * c) ^ 3 ≤ (1 : ℝ) ^ 3 := by
    rw [mul_pow, hc3, cube_identity]
    have h3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx0 3
    have h4 : (0 : ℝ) ≤ x ^ 4 := pow_nonneg hx0 4
    have h5 : (0 : ℝ) ≤ x ^ 5 := pow_nonneg hx0 5
    have h6 : (0 : ℝ) ≤ x ^ 6 := pow_nonneg hx0 6
    have h7 : (0 : ℝ) ≤ x ^ 7 := pow_nonneg hx0 7
    nlinarith [h3, h4, h5, h6, h7]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hcube

theorem poly2_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    1 + y / 2 + (3 / 8) * y ^ 2 ≤ (1 - y) ^ (-(1 : ℝ) / 2) := by
  have h1y : (0 : ℝ) < 1 - y := by linarith
  set c := (1 - y) ^ ((1 : ℝ) / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h1y _
  have hc2 : c ^ 2 = 1 - y := by
    rw [hc, ← Real.rpow_natCast ((1 - y) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul h1y.le]
    norm_num
  have hinv : (1 - y) ^ (-(1 : ℝ) / 2) = c⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg h1y.le, hc]
  rw [hinv, inv_eq_one_div, le_div_iff₀ hc0]
  have hP0 : (0 : ℝ) ≤ 1 + y / 2 + (3 / 8) * y ^ 2 := by positivity
  have hsq : ((1 + y / 2 + (3 / 8) * y ^ 2) * c) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [mul_pow, hc2, square_identity]
    have h3 : (0 : ℝ) ≤ y ^ 3 := pow_nonneg hy0 3
    have h4 : (0 : ℝ) ≤ y ^ 4 := pow_nonneg hy0 4
    have h5 : (0 : ℝ) ≤ y ^ 5 := pow_nonneg hy0 5
    nlinarith [h3, h4, h5]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq

/-! ## The two elementary minorant integrals -/

/-- `x^{-1/2} (1 + x/3 + 2x²/9)`, written as a sum of powers. -/
noncomputable def m1 (x : ℝ) : ℝ :=
  x ^ (-(1 : ℝ) / 2) + (1 / 3) * x ^ ((1 : ℝ) / 2) + (2 / 9) * x ^ ((3 : ℝ) / 2)

/-- `y^{-1/3} (1 + y/2 + 3y²/8)`, written as a sum of powers. -/
noncomputable def m2 (y : ℝ) : ℝ :=
  y ^ (-(1 : ℝ) / 3) + (1 / 2) * y ^ ((2 : ℝ) / 3) + (3 / 8) * y ^ ((5 : ℝ) / 3)

theorem intble_m1 : IntervalIntegrable m1 volume 0 (1 / 2) := by
  refine IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_
  · exact intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)).const_mul _

theorem intble_m2 : IntervalIntegrable m2 volume 0 (1 / 2) := by
  refine IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_
  · exact intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _

theorem m1_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : m1 x ≤ betaFun x := by
  rcases eq_or_lt_of_le hx0 with hz | hz
  · simp only [m1, betaFun, ← hz]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num)]
    norm_num
  · have hpos : 0 < x ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hz _
    have e1 : x ^ (-(1 : ℝ) / 2) * x = x ^ ((1 : ℝ) / 2) := by
      nth_rewrite 2 [show x = x ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hz]; norm_num
    have e2 : x ^ (-(1 : ℝ) / 2) * x ^ 2 = x ^ ((3 : ℝ) / 2) := by
      rw [show (x : ℝ) ^ (2 : ℕ) = x ^ ((2 : ℝ)) by
        rw [← Real.rpow_natCast x 2]; norm_num, ← Real.rpow_add hz]
      norm_num
    have hfac : m1 x = x ^ (-(1 : ℝ) / 2) * (1 + x / 3 + (2 / 9) * x ^ 2) := by
      simp only [m1]
      rw [mul_add, mul_add, ← e1, ← e2]
      ring
    rw [hfac]
    simp only [betaFun]
    exact mul_le_mul_of_nonneg_left (poly1_le hx0 hx) hpos.le

theorem m2_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : m2 y ≤ betaFunRefl y := by
  rcases eq_or_lt_of_le hy0 with hz | hz
  · simp only [m2, betaFunRefl, ← hz]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num)]
    norm_num
  · have hpos : 0 < y ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hz _
    have e1 : y ^ (-(1 : ℝ) / 3) * y = y ^ ((2 : ℝ) / 3) := by
      nth_rewrite 2 [show y = y ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hz]; norm_num
    have e2 : y ^ (-(1 : ℝ) / 3) * y ^ 2 = y ^ ((5 : ℝ) / 3) := by
      rw [show (y : ℝ) ^ (2 : ℕ) = y ^ ((2 : ℝ)) by
        rw [← Real.rpow_natCast y 2]; norm_num, ← Real.rpow_add hz]
      norm_num
    have hfac : m2 y = y ^ (-(1 : ℝ) / 3) * (1 + y / 2 + (3 / 8) * y ^ 2) := by
      simp only [m2]
      rw [mul_add, mul_add, ← e1, ← e2]
      ring
    rw [hfac]
    simp only [betaFunRefl]
    exact mul_le_mul_of_nonneg_left (poly2_le hy0 hy) hpos.le

/-! ## Exact evaluation of the minorant integrals -/

theorem integral_rpow_half {p : ℝ} (hp : -1 < p) :
    (∫ x in (0 : ℝ)..(1 / 2), x ^ p) = ((1 : ℝ) / 2) ^ (p + 1) / (p + 1) := by
  rw [integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  ring

theorem integral_m1 :
    (∫ x in (0 : ℝ)..(1 / 2), m1 x)
      = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (32 / 15) := by
  have h0 := integral_rpow_half (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)
  have h1 := integral_rpow_half (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)
  have h2 := integral_rpow_half (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)
  have hsplit : (∫ x in (0 : ℝ)..(1 / 2), m1 x)
      = (∫ x in (0 : ℝ)..(1 / 2), x ^ (-(1 : ℝ) / 2))
        + (1 / 3) * (∫ x in (0 : ℝ)..(1 / 2), x ^ ((1 : ℝ) / 2))
        + (2 / 9) * ∫ x in (0 : ℝ)..(1 / 2), x ^ ((3 : ℝ) / 2) := by
    simp only [m1]
    rw [intervalIntegral.integral_add (IntervalIntegrable.add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)).const_mul _),
      intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, h0, h1, h2]
  have e0 : (-(1 : ℝ) / 2 + 1) = (1 : ℝ) / 2 := by norm_num
  have e1 : ((1 : ℝ) / 2 + 1) = (3 : ℝ) / 2 := by norm_num
  have e2 : ((3 : ℝ) / 2 + 1) = (5 : ℝ) / 2 := by norm_num
  rw [e0, e1, e2]
  have f1 : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2)
      = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (1 / 2) := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have f2 : ((1 : ℝ) / 2) ^ ((5 : ℝ) / 2)
      = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (1 / 4) := by
    rw [show ((5 : ℝ) / 2) = (1 : ℝ) / 2 + 2 by norm_num,
      Real.rpow_add (by norm_num)]
    norm_num
  rw [f1, f2]
  ring

theorem integral_m2 :
    (∫ y in (0 : ℝ)..(1 / 2), m2 y)
      = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (2157 / 1280) := by
  have h0 := integral_rpow_half (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)
  have h1 := integral_rpow_half (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)
  have h2 := integral_rpow_half (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)
  have hsplit : (∫ y in (0 : ℝ)..(1 / 2), m2 y)
      = (∫ y in (0 : ℝ)..(1 / 2), y ^ (-(1 : ℝ) / 3))
        + (1 / 2) * (∫ y in (0 : ℝ)..(1 / 2), y ^ ((2 : ℝ) / 3))
        + (3 / 8) * ∫ y in (0 : ℝ)..(1 / 2), y ^ ((5 : ℝ) / 3) := by
    simp only [m2]
    rw [intervalIntegral.integral_add (IntervalIntegrable.add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _),
      intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, h0, h1, h2]
  have e0 : (-(1 : ℝ) / 3 + 1) = (2 : ℝ) / 3 := by norm_num
  have e1 : ((2 : ℝ) / 3 + 1) = (5 : ℝ) / 3 := by norm_num
  have e2 : ((5 : ℝ) / 3 + 1) = (8 : ℝ) / 3 := by norm_num
  rw [e0, e1, e2]
  have f1 : ((1 : ℝ) / 2) ^ ((5 : ℝ) / 3)
      = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (1 / 2) := by
    rw [show ((5 : ℝ) / 3) = (2 : ℝ) / 3 + 1 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have f2 : ((1 : ℝ) / 2) ^ ((8 : ℝ) / 3)
      = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (1 / 4) := by
    rw [show ((8 : ℝ) / 3) = (2 : ℝ) / 3 + 2 by norm_num,
      Real.rpow_add (by norm_num)]
    norm_num
  rw [f1, f2]
  ring

/-! ## Rational brackets for the two radicals -/

theorem half_sqrt_ge : (7071 : ℝ) / 10000 ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
  have hbase : (0 : ℝ) < 1 / 2 := by norm_num
  have hsq : ((7071 : ℝ) / 10000) ^ (2 : ℕ) ≤ (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
    have hR : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (1 : ℝ) / 2 := by
      rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

theorem half_cbrt_sq_ge : (62996 : ℝ) / 100000 ≤ ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) := by
  have hbase : (0 : ℝ) < 1 / 2 := by norm_num
  have hcube : ((62996 : ℝ) / 100000) ^ (3 : ℕ) ≤ (((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    have hR : (((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (1 : ℝ) / 4 := by
      rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

/-! ## The certified lower bound -/

theorem beta_left_ge :
    ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (32 / 15) ≤ ∫ x in (0 : ℝ)..(1 / 2), betaFun x := by
  rw [← integral_m1]
  refine intervalIntegral.integral_mono_on (by norm_num) intble_m1 intble_left ?_
  intro x hx
  exact m1_le hx.1 hx.2

theorem beta_right_ge :
    ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (2157 / 1280)
      ≤ ∫ y in (0 : ℝ)..(1 / 2), betaFunRefl y := by
  rw [← integral_m2]
  refine intervalIntegral.integral_mono_on (by norm_num) intble_m2 intble_refl ?_
  intro y hy
  exact m2_le hy.1 hy.2

/-- **Certified value bracket for the Part VII Beta constant.**
`B(1/2,2/3) = ∫₀¹ x^{-1/2}(1-x)^{-1/3} dx ≥ 2.57` (true value `2.58710…`). -/
theorem Beta_ge : (257 : ℝ) / 100 ≤ Beta := by
  have hl := beta_left_ge
  have hr := beta_right_ge
  have hs1 := half_sqrt_ge
  have hs2 := half_cbrt_sq_ge
  rw [beta_split, beta_right_eq]
  nlinarith [hl, hr, hs1, hs2]

end LeanEhpD3.BetaBound
