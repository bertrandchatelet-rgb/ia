import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound

/-!
# Upper bound `B(1/2,2/3) ≤ 2.591`

Cubic majorants on `[0,1/2]` for `(1-x)^{-1/3}` and `(1-y)^{-1/2}`,
cleared by the same algebraic scheme as `BetaBound` (but with an extra
`x³` / `y³` term so that the comparison goes the other way).
-/

namespace LeanEhpD3.BetaBound

open Real MeasureTheory Set intervalIntegral

/-! ## Clearing identities -/

theorem cube_maj_identity (x : ℝ) :
    (1 + x / 3 + (2 / 9) * x ^ 2 + (151 / 500) * x ^ 3) ^ 3 * (1 - x) - 1 =
      -x ^ 3 *
        (2509911279 * x ^ 7 + 3030731721 * x ^ 6 + 6847321500 * x ^ 5 +
            25775929000 * x ^ 4 + 12202356500 * x ^ 3 + 24923250000 * x ^ 2 +
            51144750000 * x - 35309250000) /
          91125000000 := by
  ring

theorem square_maj_identity (y : ℝ) :
    (1 + y / 2 + (3 / 8) * y ^ 2 + (17 / 30) * y ^ 3) ^ 2 * (1 - y) - 1 =
      -y ^ 3 * (4624 * y ^ 4 + 1496 * y ^ 3 + 4065 * y ^ 2 + 11535 * y - 7320) /
          14400 := by
  ring

private noncomputable def P7 (x : ℝ) : ℝ :=
  2509911279 * x ^ 7 + 3030731721 * x ^ 6 + 6847321500 * x ^ 5 +
    25775929000 * x ^ 4 + 12202356500 * x ^ 3 + 24923250000 * x ^ 2 +
    51144750000 * x - 35309250000

private noncomputable def Q4 (y : ℝ) : ℝ :=
  4624 * y ^ 4 + 1496 * y ^ 3 + 4065 * y ^ 2 + 11535 * y - 7320

theorem P7_half_neg : P7 ((1 : ℝ) / 2) < 0 := by
  unfold P7; norm_num

theorem Q4_half_neg : Q4 ((1 : ℝ) / 2) < 0 := by
  unfold Q4; norm_num

theorem P7_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : P7 x ≤ P7 (1 / 2) := by
  unfold P7
  have h1 : x ≤ (1 : ℝ) / 2 := hx
  have p2 : x ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hx0 h1 2
  have p3 : x ^ 3 ≤ ((1 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hx0 h1 3
  have p4 : x ^ 4 ≤ ((1 : ℝ) / 2) ^ 4 := pow_le_pow_left₀ hx0 h1 4
  have p5 : x ^ 5 ≤ ((1 : ℝ) / 2) ^ 5 := pow_le_pow_left₀ hx0 h1 5
  have p6 : x ^ 6 ≤ ((1 : ℝ) / 2) ^ 6 := pow_le_pow_left₀ hx0 h1 6
  have p7 : x ^ 7 ≤ ((1 : ℝ) / 2) ^ 7 := pow_le_pow_left₀ hx0 h1 7
  nlinarith

theorem Q4_le_half {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : Q4 y ≤ Q4 (1 / 2) := by
  unfold Q4
  have h1 : y ≤ (1 : ℝ) / 2 := hy
  have p2 : y ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hy0 h1 2
  have p3 : y ^ 3 ≤ ((1 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hy0 h1 3
  have p4 : y ^ 4 ≤ ((1 : ℝ) / 2) ^ 4 := pow_le_pow_left₀ hy0 h1 4
  nlinarith

theorem poly1_maj {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x) ^ (-(1 : ℝ) / 3) ≤
      1 + x / 3 + (2 / 9) * x ^ 2 + (151 / 500) * x ^ 3 := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  set c := (1 - x) ^ ((1 : ℝ) / 3) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h1x _
  have hc3 : c ^ 3 = 1 - x := by
    rw [hc, ← Real.rpow_natCast ((1 - x) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul h1x.le]
    norm_num
  have hinv : (1 - x) ^ (-(1 : ℝ) / 3) = c⁻¹ := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg h1x.le, hc]
  rw [hinv, inv_eq_one_div, div_le_iff₀ hc0]
  set P := (1 : ℝ) + x / 3 + (2 / 9) * x ^ 2 + (151 / 500) * x ^ 3
  have hP0 : (0 : ℝ) ≤ P := by
    dsimp [P]; positivity
  have hclear : P ^ 3 * (1 - x) - 1 =
      -x ^ 3 * P7 x / 91125000000 := by
    simpa [P, P7] using cube_maj_identity x
  have hP7 : P7 x ≤ 0 :=
    le_of_lt (lt_of_le_of_lt (P7_le_half hx0 hx) P7_half_neg)
  have hx3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx0 3
  have hge : (1 : ℝ) ≤ P ^ 3 * (1 - x) := by
    have hnonneg : (0 : ℝ) ≤ -x ^ 3 * P7 x / 91125000000 := by
      have hden : (0 : ℝ) ≤ (91125000000 : ℝ) := by norm_num
      exact div_nonneg (by nlinarith [hP7, hx3]) hden
    have hsub : (0 : ℝ) ≤ P ^ 3 * (1 - x) - 1 := by
      rw [hclear]; exact hnonneg
    linarith
  have hPc : (0 : ℝ) ≤ P * c := mul_nonneg hP0 hc0.le
  have : (1 : ℝ) ^ 3 ≤ (P * c) ^ 3 := by
    have h : (1 : ℝ) ≤ (P * c) ^ 3 := by
      calc (1 : ℝ) ≤ P ^ 3 * (1 - x) := hge
        _ = P ^ 3 * c ^ 3 := by rw [hc3]
        _ = (P * c) ^ 3 := by ring
    simpa using h
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hPc this

theorem poly2_maj {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    (1 - y) ^ (-(1 : ℝ) / 2) ≤
      1 + y / 2 + (3 / 8) * y ^ 2 + (17 / 30) * y ^ 3 := by
  have h1y : (0 : ℝ) < 1 - y := by linarith
  set c := (1 - y) ^ ((1 : ℝ) / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos h1y _
  have hc2 : c ^ 2 = 1 - y := by
    rw [hc, ← Real.rpow_natCast ((1 - y) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul h1y.le]
    norm_num
  have hinv : (1 - y) ^ (-(1 : ℝ) / 2) = c⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg h1y.le, hc]
  rw [hinv, inv_eq_one_div, div_le_iff₀ hc0]
  set R := (1 : ℝ) + y / 2 + (3 / 8) * y ^ 2 + (17 / 30) * y ^ 3
  have hR0 : (0 : ℝ) ≤ R := by
    dsimp [R]; positivity
  have hclear : R ^ 2 * (1 - y) - 1 = -y ^ 3 * Q4 y / 14400 := by
    simpa [R, Q4] using square_maj_identity y
  have hQ : Q4 y ≤ 0 :=
    le_of_lt (lt_of_le_of_lt (Q4_le_half hy0 hy) Q4_half_neg)
  have hy3 : (0 : ℝ) ≤ y ^ 3 := pow_nonneg hy0 3
  have hge : (1 : ℝ) ≤ R ^ 2 * (1 - y) := by
    have hnonneg : (0 : ℝ) ≤ -y ^ 3 * Q4 y / 14400 := by
      have hden : (0 : ℝ) ≤ (14400 : ℝ) := by norm_num
      exact div_nonneg (by nlinarith [hQ, hy3]) hden
    have hsub : (0 : ℝ) ≤ R ^ 2 * (1 - y) - 1 := by
      rw [hclear]; exact hnonneg
    linarith
  have hRc : (0 : ℝ) ≤ R * c := mul_nonneg hR0 hc0.le
  have : (1 : ℝ) ^ 2 ≤ (R * c) ^ 2 := by
    have h : (1 : ℝ) ≤ (R * c) ^ 2 := by
      calc (1 : ℝ) ≤ R ^ 2 * (1 - y) := hge
        _ = R ^ 2 * c ^ 2 := by rw [hc2]
        _ = (R * c) ^ 2 := by ring
    simpa using h
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hRc this

/-! ## Majorant integrands -/

noncomputable def M1u (x : ℝ) : ℝ :=
  x ^ (-(1 : ℝ) / 2) + (1 / 3) * x ^ ((1 : ℝ) / 2) + (2 / 9) * x ^ ((3 : ℝ) / 2) +
    (151 / 500) * x ^ ((5 : ℝ) / 2)

noncomputable def M2u (y : ℝ) : ℝ :=
  y ^ (-(1 : ℝ) / 3) + (1 / 2) * y ^ ((2 : ℝ) / 3) + (3 / 8) * y ^ ((5 : ℝ) / 3) +
    (17 / 30) * y ^ ((8 : ℝ) / 3)

theorem intble_M1u : IntervalIntegrable M1u volume 0 (1 / 2) := by
  refine IntervalIntegrable.add (IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_) ?_
  · exact intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (5 : ℝ) / 2)).const_mul _

theorem intble_M2u : IntervalIntegrable M2u volume 0 (1 / 2) := by
  refine IntervalIntegrable.add (IntervalIntegrable.add (IntervalIntegrable.add ?_ ?_) ?_) ?_
  · exact intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _
  · exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < (8 : ℝ) / 3)).const_mul _

theorem betaFun_le_M1u {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    betaFun x ≤ M1u x := by
  rcases eq_or_lt_of_le hx0 with hz | hz
  · simp only [M1u, betaFun, ← hz]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    norm_num
  · have hpos : 0 < x ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hz _
    have e1 : x ^ (-(1 : ℝ) / 2) * x = x ^ ((1 : ℝ) / 2) := by
      nth_rewrite 2 [show x = x ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hz]; norm_num
    have e2 : x ^ (-(1 : ℝ) / 2) * x ^ 2 = x ^ ((3 : ℝ) / 2) := by
      rw [show (x : ℝ) ^ (2 : ℕ) = x ^ ((2 : ℝ)) by
        rw [← Real.rpow_natCast x 2]; norm_num, ← Real.rpow_add hz]
      norm_num
    have e3 : x ^ (-(1 : ℝ) / 2) * x ^ 3 = x ^ ((5 : ℝ) / 2) := by
      rw [show (x : ℝ) ^ (3 : ℕ) = x ^ ((3 : ℝ)) by
        rw [← Real.rpow_natCast x 3]; norm_num, ← Real.rpow_add hz]
      norm_num
    have hfac : M1u x =
        x ^ (-(1 : ℝ) / 2) *
          (1 + x / 3 + (2 / 9) * x ^ 2 + (151 / 500) * x ^ 3) := by
      simp only [M1u]
      rw [mul_add, mul_add, mul_add, ← e1, ← e2, ← e3]
      ring
    rw [hfac]
    simp only [betaFun]
    exact mul_le_mul_of_nonneg_left (poly1_maj hx0 hx) hpos.le

theorem betaFunRefl_le_M2u {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    betaFunRefl y ≤ M2u y := by
  rcases eq_or_lt_of_le hy0 with hz | hz
  · simp only [M2u, betaFunRefl, ← hz]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    norm_num
  · have hpos : 0 < y ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hz _
    have e1 : y ^ (-(1 : ℝ) / 3) * y = y ^ ((2 : ℝ) / 3) := by
      nth_rewrite 2 [show y = y ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hz]; norm_num
    have e2 : y ^ (-(1 : ℝ) / 3) * y ^ 2 = y ^ ((5 : ℝ) / 3) := by
      rw [show (y : ℝ) ^ (2 : ℕ) = y ^ ((2 : ℝ)) by
        rw [← Real.rpow_natCast y 2]; norm_num, ← Real.rpow_add hz]
      norm_num
    have e3 : y ^ (-(1 : ℝ) / 3) * y ^ 3 = y ^ ((8 : ℝ) / 3) := by
      rw [show (y : ℝ) ^ (3 : ℕ) = y ^ ((3 : ℝ)) by
        rw [← Real.rpow_natCast y 3]; norm_num, ← Real.rpow_add hz]
      norm_num
    have hfac : M2u y =
        y ^ (-(1 : ℝ) / 3) *
          (1 + y / 2 + (3 / 8) * y ^ 2 + (17 / 30) * y ^ 3) := by
      simp only [M2u]
      rw [mul_add, mul_add, mul_add, ← e1, ← e2, ← e3]
      ring
    rw [hfac]
    simp only [betaFunRefl]
    exact mul_le_mul_of_nonneg_left (poly2_maj hy0 hy) hpos.le

/-! ## Exact majorant integrals -/

theorem integral_M1u :
    (∫ x in (0 : ℝ)..(1 / 2), M1u x) =
      ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (90053 / 42000) := by
  have h0 := integral_rpow_half (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)
  have h1 := integral_rpow_half (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)
  have h2 := integral_rpow_half (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)
  have h3 := integral_rpow_half (by norm_num : (-1 : ℝ) < (5 : ℝ) / 2)
  have hsplit : (∫ x in (0 : ℝ)..(1 / 2), M1u x)
      = (∫ x in (0 : ℝ)..(1 / 2), x ^ (-(1 : ℝ) / 2))
        + (1 / 3) * (∫ x in (0 : ℝ)..(1 / 2), x ^ ((1 : ℝ) / 2))
        + (2 / 9) * (∫ x in (0 : ℝ)..(1 / 2), x ^ ((3 : ℝ) / 2))
        + (151 / 500) * ∫ x in (0 : ℝ)..(1 / 2), x ^ ((5 : ℝ) / 2) := by
    simp only [M1u]
    rw [intervalIntegral.integral_add (IntervalIntegrable.add (IntervalIntegrable.add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (5 : ℝ) / 2)).const_mul _),
      intervalIntegral.integral_add (IntervalIntegrable.add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)).const_mul _),
      intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit, h0, h1, h2, h3]
  have e0 : (-(1 : ℝ) / 2 + 1) = (1 : ℝ) / 2 := by norm_num
  have e1 : ((1 : ℝ) / 2 + 1) = (3 : ℝ) / 2 := by norm_num
  have e2 : ((3 : ℝ) / 2 + 1) = (5 : ℝ) / 2 := by norm_num
  have e3 : ((5 : ℝ) / 2 + 1) = (7 : ℝ) / 2 := by norm_num
  rw [e0, e1, e2, e3]
  have f1 : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2)
      = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (1 / 2) := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have f2 : ((1 : ℝ) / 2) ^ ((5 : ℝ) / 2)
      = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (1 / 4) := by
    rw [show ((5 : ℝ) / 2) = (1 : ℝ) / 2 + 2 by norm_num,
      Real.rpow_add (by norm_num)]; norm_num
  have f3 : ((1 : ℝ) / 2) ^ ((7 : ℝ) / 2)
      = ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (1 / 8) := by
    rw [show ((7 : ℝ) / 2) = (1 : ℝ) / 2 + 3 by norm_num,
      Real.rpow_add (by norm_num)]; norm_num
  rw [f1, f2, f3]
  ring

theorem integral_M2u :
    (∫ y in (0 : ℝ)..(1 / 2), M2u y) =
      ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (23999 / 14080) := by
  have h0 := integral_rpow_half (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)
  have h1 := integral_rpow_half (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)
  have h2 := integral_rpow_half (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)
  have h3 := integral_rpow_half (by norm_num : (-1 : ℝ) < (8 : ℝ) / 3)
  have hsplit : (∫ y in (0 : ℝ)..(1 / 2), M2u y)
      = (∫ y in (0 : ℝ)..(1 / 2), y ^ (-(1 : ℝ) / 3))
        + (1 / 2) * (∫ y in (0 : ℝ)..(1 / 2), y ^ ((2 : ℝ) / 3))
        + (3 / 8) * (∫ y in (0 : ℝ)..(1 / 2), y ^ ((5 : ℝ) / 3))
        + (17 / 30) * ∫ y in (0 : ℝ)..(1 / 2), y ^ ((8 : ℝ) / 3) := by
    simp only [M2u]
    rw [intervalIntegral.integral_add (IntervalIntegrable.add (IntervalIntegrable.add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (8 : ℝ) / 3)).const_mul _),
      intervalIntegral.integral_add (IntervalIntegrable.add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _))
      ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < (5 : ℝ) / 3)).const_mul _),
      intervalIntegral.integral_add
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
        ((intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < (2 : ℝ) / 3)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit, h0, h1, h2, h3]
  have e0 : (-(1 : ℝ) / 3 + 1) = (2 : ℝ) / 3 := by norm_num
  have e1 : ((2 : ℝ) / 3 + 1) = (5 : ℝ) / 3 := by norm_num
  have e2 : ((5 : ℝ) / 3 + 1) = (8 : ℝ) / 3 := by norm_num
  have e3 : ((8 : ℝ) / 3 + 1) = (11 : ℝ) / 3 := by norm_num
  rw [e0, e1, e2, e3]
  have f1 : ((1 : ℝ) / 2) ^ ((5 : ℝ) / 3)
      = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (1 / 2) := by
    rw [show ((5 : ℝ) / 3) = (2 : ℝ) / 3 + 1 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have f2 : ((1 : ℝ) / 2) ^ ((8 : ℝ) / 3)
      = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (1 / 4) := by
    rw [show ((8 : ℝ) / 3) = (2 : ℝ) / 3 + 2 by norm_num,
      Real.rpow_add (by norm_num)]; norm_num
  have f3 : ((1 : ℝ) / 2) ^ ((11 : ℝ) / 3)
      = ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (1 / 8) := by
    rw [show ((11 : ℝ) / 3) = (2 : ℝ) / 3 + 3 by norm_num,
      Real.rpow_add (by norm_num)]; norm_num
  rw [f1, f2, f3]
  ring

/-! ## Radical upper brackets -/

theorem half_sqrt_le : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) ≤ (7072 : ℝ) / 10000 := by
  have hbase : (0 : ℝ) < 1 / 2 := by norm_num
  have hsq : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) ≤
      ((7072 : ℝ) / 10000) ^ (2 : ℕ) := by
    have hR : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (1 : ℝ) / 2 := by
      rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

theorem half_cbrt_sq_le :
    ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) ≤ (62997 : ℝ) / 100000 := by
  have hbase : (0 : ℝ) < 1 / 2 := by norm_num
  have hcube : (((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤
      ((62997 : ℝ) / 100000) ^ (3 : ℕ) := by
    have hR : (((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (1 : ℝ) / 4 := by
      rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hcube

theorem beta_left_le :
    (∫ x in (0 : ℝ)..(1 / 2), betaFun x) ≤
      ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (90053 / 42000) := by
  rw [← integral_M1u]
  refine intervalIntegral.integral_mono_on (by norm_num) intble_left intble_M1u ?_
  intro x hx
  exact betaFun_le_M1u hx.1 hx.2

theorem beta_right_le :
    (∫ y in (0 : ℝ)..(1 / 2), betaFunRefl y) ≤
      ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (23999 / 14080) := by
  rw [← integral_M2u]
  refine intervalIntegral.integral_mono_on (by norm_num) intble_refl intble_M2u ?_
  intro y hy
  exact betaFunRefl_le_M2u hy.1 hy.2

/-- **Certified upper bracket:** `B(1/2,2/3) ≤ 2.591`. -/
theorem Beta_le : Beta ≤ (2591 : ℝ) / 1000 := by
  have hl := beta_left_le
  have hr := beta_right_le
  have hs1 := half_sqrt_le
  have hs2 := half_cbrt_sq_le
  rw [beta_split, beta_right_eq]
  have hL :
      ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * (90053 / 42000) ≤
        ((7072 : ℝ) / 10000) * (90053 / 42000) :=
    mul_le_mul_of_nonneg_right hs1 (by norm_num)
  have hR :
      ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) * (23999 / 14080) ≤
        ((62997 : ℝ) / 100000) * (23999 / 14080) :=
    mul_le_mul_of_nonneg_right hs2 (by norm_num)
  have hsum :
      ((7072 : ℝ) / 10000) * (90053 / 42000) +
          ((62997 : ℝ) / 100000) * (23999 / 14080) ≤
        (2591 : ℝ) / 1000 := by
    norm_num
  nlinarith [hl, hr, hL, hR, hsum]

end LeanEhpD3.BetaBound
