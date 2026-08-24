import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound
import LeanEhpD3.BetaBoundUpper
import LeanEhpD3.GammaBeta
import LeanEhpD3.DeltaRoute2
import LeanEhpD3.DeltaRoute2Chord

/-!
# Route 2 — `gapFlat B₀ (1/5) ≥ 41/25`

Under `Beta ≤ 2591/1000` and `B₀ ≥ 727/100` (discharged by `LeanEhpD3.BetaBound.Beta_le` / `B16_ge`).
-/

namespace LeanEhpD3.DeltaRoute2

open Real LeanEhpD3.BetaBound LeanEhpD3.GammaBeta

/-! ## Sixth-root majorants -/

theorem one_fifth_pow6_le :
    ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) ≤ (765 : ℝ) / 1000 := by
  have hL : (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (1 : ℝ) / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    norm_num
  have hpow : (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤
      ((765 : ℝ) / 1000) ^ (6 : ℕ) := by rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

theorem four_fifths_pow6_le :
    ((4 : ℝ) / 5) ^ ((1 : ℝ) / 6) ≤ (964 : ℝ) / 1000 := by
  have hL : (((4 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (4 : ℝ) / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    norm_num
  have hpow : (((4 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤
      ((964 : ℝ) / 1000) ^ (6 : ℕ) := by rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

theorem rpow_seven_six {a : ℝ} (ha : 0 < a) :
    a ^ ((7 : ℝ) / 6) = a ^ ((1 : ℝ) / 6) * a := by
  rw [show (7 : ℝ) / 6 = (1 : ℝ) / 6 + 1 by norm_num, Real.rpow_add ha, Real.rpow_one]

theorem rpow_thirteen_six {a : ℝ} (ha : 0 < a) :
    a ^ ((13 : ℝ) / 6) = a ^ ((1 : ℝ) / 6) * a ^ 2 := by
  rw [show (13 : ℝ) / 6 = (1 : ℝ) / 6 + 2 by norm_num, Real.rpow_add ha]
  norm_num

/-! ## Bounds on `(·)^{-1/2}` by squaring -/

theorem four_fifths_neg_half_sq :
    (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) = (5 : ℝ) / 4 := by
  have hpos : (0 : ℝ) ≤ 4 / 5 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

theorem four_fifths_neg_half_le :
    ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) ≤ (161 : ℝ) / 144 := by
  have hpos : (0 : ℝ) < ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hsq : (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) ≤
      ((161 : ℝ) / 144) ^ (2 : ℕ) := by
    rw [four_fifths_neg_half_sq]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq

theorem one_fifth_neg_half_sq :
    (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) = (5 : ℝ) := by
  have hpos : (0 : ℝ) ≤ (1 : ℝ) / 5 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

theorem one_fifth_neg_half_le :
    ((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) ≤ (161 : ℝ) / 72 := by
  have hpos : (0 : ℝ) < ((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hsq : (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) ≤
      ((161 : ℝ) / 72) ^ (2 : ℕ) := by
    rw [one_fifth_neg_half_sq]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq

/-! ## `μ` bounds -/

theorem mu_one_fifth_le : mu ((1 : ℝ) / 5) ≤ (65 : ℝ) / 144 := by
  have hμ : mu ((1 : ℝ) / 5) =
      (25 : ℝ) * (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) - (11 : ℝ) / 10) := by
    unfold mu
    -- `1 - 1/5 = 4/5`, `(1/5)^2 = 1/25`
    have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    have h2 : ((1 : ℝ) / 5) ^ 2 = (1 : ℝ) / 25 := by norm_num
    simp only [h1, h2]
    field_simp; ring
  have : mu ((1 : ℝ) / 5) ≤
      (25 : ℝ) * ((161 : ℝ) / 144 - (11 : ℝ) / 10) := by
    rw [hμ]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith [four_fifths_neg_half_le]
  have hval : (25 : ℝ) * ((161 : ℝ) / 144 - (11 : ℝ) / 10) = (65 : ℝ) / 144 := by
    norm_num
  rwa [hval] at this

theorem mu_four_fifths_le : mu ((4 : ℝ) / 5) ≤ (1505 : ℝ) / 1152 := by
  have hμ : mu ((4 : ℝ) / 5) =
      ((25 : ℝ) / 16) * (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) - (7 : ℝ) / 5) := by
    unfold mu
    have h1 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    have h2 : ((4 : ℝ) / 5) ^ 2 = (16 : ℝ) / 25 := by norm_num
    simp only [h1, h2]
    field_simp; ring
  have : mu ((4 : ℝ) / 5) ≤
      ((25 : ℝ) / 16) * ((161 : ℝ) / 72 - (7 : ℝ) / 5) := by
    rw [hμ]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    linarith [one_fifth_neg_half_le]
  have hval :
      ((25 : ℝ) / 16) * ((161 : ℝ) / 72 - (7 : ℝ) / 5) = (1505 : ℝ) / 1152 := by
    norm_num
  rwa [hval] at this

theorem mu_one_fifth_nonneg : (0 : ℝ) ≤ mu ((1 : ℝ) / 5) := by
  -- `(4/5)^{-1/2} ≥ 11/10` by squaring: `5/4 ≥ 121/100`
  have hsq : ((11 : ℝ) / 10) ^ (2 : ℕ) ≤
      (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) := by
    rw [four_fifths_neg_half_sq]; norm_num
  have hle : (11 : ℝ) / 10 ≤ ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) :=
    le_of_pow_le_pow_left₀ (by norm_num)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) _) hsq
  have hμ : mu ((1 : ℝ) / 5) =
      (25 : ℝ) * (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) - (11 : ℝ) / 10) := by
    unfold mu
    have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    have h2 : ((1 : ℝ) / 5) ^ 2 = (1 : ℝ) / 25 := by norm_num
    simp only [h1, h2]; field_simp; ring
  rw [hμ]; nlinarith

theorem mu_four_fifths_nonneg : (0 : ℝ) ≤ mu ((4 : ℝ) / 5) := by
  have hsq : ((7 : ℝ) / 5) ^ (2 : ℕ) ≤
      (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) := by
    rw [one_fifth_neg_half_sq]; norm_num
  have hle : (7 : ℝ) / 5 ≤ ((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) :=
    le_of_pow_le_pow_left₀ (by norm_num)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5) _) hsq
  have hμ : mu ((4 : ℝ) / 5) =
      ((25 : ℝ) / 16) * (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) - (7 : ℝ) / 5) := by
    unfold mu
    have h1 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    have h2 : ((4 : ℝ) / 5) ^ 2 = (16 : ℝ) / 25 := by norm_num
    simp only [h1, h2]; field_simp; ring
  rw [hμ]; nlinarith

/-! ## `Λ♯` majorants -/

noncomputable def Lam1maj : ℝ := (2078 : ℝ) / 1000
noncomputable def Lam4maj : ℝ := (3551 : ℝ) / 1000

theorem Lam_maj_gap_arith :
    (41 : ℝ) / 25 ≤ (727 : ℝ) / 100 - Lam1maj - Lam4maj := by
  unfold Lam1maj Lam4maj; norm_num

theorem LambdaSharp_expand (a : ℝ) :
    LambdaSharp a =
      a ^ ((1 : ℝ) / 6) * Beta +
        (1 / 2) * a ^ ((7 : ℝ) / 6) * ((3 : ℝ) / 7) * Beta +
        mu a * a ^ ((13 : ℝ) / 6) * ((27 : ℝ) / 91) * Beta := by
  simp only [LambdaSharp, Beta32, Beta52]; ring

theorem LambdaSharp_one_fifth_le (hB : Beta ≤ (2591 : ℝ) / 1000) :
    LambdaSharp ((1 : ℝ) / 5) ≤ Lam1maj := by
  have ha : (0 : ℝ) < (1 : ℝ) / 5 := by norm_num
  have hBeta0 : (0 : ℝ) ≤ Beta :=
    le_trans (by norm_num : (0 : ℝ) ≤ 257 / 100) BetaBound.Beta_ge
  have hx := one_fifth_pow6_le
  set X := (765 : ℝ) / 1000
  set Y := X * (1 / 5)
  set Z := ((65 : ℝ) / 144) * (X * (1 / 25))
  have hy : ((1 : ℝ) / 5) ^ ((7 : ℝ) / 6) ≤ Y := by
    rw [rpow_seven_six ha]
    exact mul_le_mul hx (le_of_eq rfl) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by unfold X; norm_num)
  have hz :
      mu ((1 : ℝ) / 5) * ((1 : ℝ) / 5) ^ ((13 : ℝ) / 6) ≤ Z := by
    have hpow : ((1 : ℝ) / 5) ^ ((13 : ℝ) / 6) ≤ X * (1 / 25) := by
      rw [rpow_thirteen_six ha, show ((1 : ℝ) / 5) ^ 2 = (1 : ℝ) / 25 by norm_num]
      exact mul_le_mul hx (le_of_eq rfl) (by norm_num : (0 : ℝ) ≤ 1 / 25)
        (by unfold X; norm_num)
    have hmul := mul_le_mul mu_one_fifth_le hpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) _)
      (by norm_num : (0 : ℝ) ≤ 65 / 144)
    simpa [Z] using hmul
  have h1 : ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) * Beta ≤ X * ((2591 : ℝ) / 1000) :=
    mul_le_mul hx hB hBeta0 (by unfold X; norm_num)
  have h2 :
      (1 / 2) * ((1 : ℝ) / 5) ^ ((7 : ℝ) / 6) * ((3 : ℝ) / 7) * Beta ≤
        (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) := by
    have hmul := mul_le_mul hy hB hBeta0 (by unfold Y X; norm_num)
    have hc : (0 : ℝ) ≤ (1 / 2) * ((3 : ℝ) / 7) := by norm_num
    nlinarith [hmul, hc]
  have h3 :
      mu ((1 : ℝ) / 5) * ((1 : ℝ) / 5) ^ ((13 : ℝ) / 6) * ((27 : ℝ) / 91) * Beta ≤
        Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) := by
    have hmul := mul_le_mul hz hB hBeta0 (by unfold Z X; norm_num)
    have hc : (0 : ℝ) ≤ (27 : ℝ) / 91 := by norm_num
    nlinarith [hmul, hc]
  have hrhs :
      X * ((2591 : ℝ) / 1000) + (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) +
          Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) ≤ Lam1maj := by
    unfold X Y Z Lam1maj; norm_num
  have hex := LambdaSharp_expand ((1 : ℝ) / 5)
  calc LambdaSharp ((1 : ℝ) / 5)
      = _ := hex
    _ ≤ X * ((2591 : ℝ) / 1000) + (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) +
          Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) := by linarith [h1, h2, h3]
    _ ≤ Lam1maj := hrhs

theorem LambdaSharp_four_fifths_le (hB : Beta ≤ (2591 : ℝ) / 1000) :
    LambdaSharp ((4 : ℝ) / 5) ≤ Lam4maj := by
  have ha : (0 : ℝ) < (4 : ℝ) / 5 := by norm_num
  have hBeta0 : (0 : ℝ) ≤ Beta :=
    le_trans (by norm_num : (0 : ℝ) ≤ 257 / 100) BetaBound.Beta_ge
  have hx := four_fifths_pow6_le
  set X := (964 : ℝ) / 1000
  set Y := X * (4 / 5)
  set Z := ((1505 : ℝ) / 1152) * (X * (16 / 25))
  have hy : ((4 : ℝ) / 5) ^ ((7 : ℝ) / 6) ≤ Y := by
    rw [rpow_seven_six ha]
    exact mul_le_mul hx (le_of_eq rfl) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by unfold X; norm_num)
  have hz : mu ((4 : ℝ) / 5) * ((4 : ℝ) / 5) ^ ((13 : ℝ) / 6) ≤ Z := by
    have hpow : ((4 : ℝ) / 5) ^ ((13 : ℝ) / 6) ≤ X * (16 / 25) := by
      rw [rpow_thirteen_six ha, show ((4 : ℝ) / 5) ^ 2 = (16 : ℝ) / 25 by norm_num]
      exact mul_le_mul hx (le_of_eq rfl) (by norm_num : (0 : ℝ) ≤ 16 / 25)
        (by unfold X; norm_num)
    have hmul := mul_le_mul mu_four_fifths_le hpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) _)
      (by norm_num : (0 : ℝ) ≤ 1505 / 1152)
    simpa [Z] using hmul
  have h1 : ((4 : ℝ) / 5) ^ ((1 : ℝ) / 6) * Beta ≤ X * ((2591 : ℝ) / 1000) :=
    mul_le_mul hx hB hBeta0 (by unfold X; norm_num)
  have h2 :
      (1 / 2) * ((4 : ℝ) / 5) ^ ((7 : ℝ) / 6) * ((3 : ℝ) / 7) * Beta ≤
        (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) := by
    have hmul := mul_le_mul hy hB hBeta0 (by unfold Y X; norm_num)
    have hc : (0 : ℝ) ≤ (1 / 2) * ((3 : ℝ) / 7) := by norm_num
    nlinarith [hmul, hc]
  have h3 :
      mu ((4 : ℝ) / 5) * ((4 : ℝ) / 5) ^ ((13 : ℝ) / 6) * ((27 : ℝ) / 91) * Beta ≤
        Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) := by
    have hmul := mul_le_mul hz hB hBeta0 (by unfold Z X; norm_num)
    have hc : (0 : ℝ) ≤ (27 : ℝ) / 91 := by norm_num
    nlinarith [hmul, hc]
  have hrhs :
      X * ((2591 : ℝ) / 1000) + (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) +
          Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) ≤ Lam4maj := by
    unfold X Y Z Lam4maj; norm_num
  have hex := LambdaSharp_expand ((4 : ℝ) / 5)
  calc LambdaSharp ((4 : ℝ) / 5)
      = _ := hex
    _ ≤ X * ((2591 : ℝ) / 1000) + (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) +
          Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) := by linarith [h1, h2, h3]
    _ ≤ Lam4maj := hrhs

/-! ## Symmetric sum on Route 2 -/

noncomputable def LambdaSharpSum (ε : ℝ) : ℝ :=
  LambdaSharp ε + LambdaSharp (1 - ε)

theorem LambdaSharpSum_symm {ε : ℝ} :
    LambdaSharpSum ε = LambdaSharpSum (1 - ε) := by
  unfold LambdaSharpSum; ring

theorem LambdaSharpSum_fifth_le_Lammaj :
    LambdaSharpSum ((1 : ℝ) / 5) ≤ Lam1maj + Lam4maj := by
  unfold LambdaSharpSum
  linarith [LambdaSharp_one_fifth_le LeanEhpD3.BetaBound.Beta_le, LambdaSharp_four_fifths_le LeanEhpD3.BetaBound.Beta_le]

/-! ## Half majorants (for the Route-2 window) -/

theorem half_pow6_le :
    ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) ≤ (932 : ℝ) / 1000 := by
  have hL : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (1 : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hpow : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤
      ((932 : ℝ) / 1000) ^ (6 : ℕ) := by rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

theorem half_neg_half_sq :
    (((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) = 2 := by
  have hpos : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

theorem half_neg_half_le :
    ((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2)) ≤ (142 : ℝ) / 100 := by
  have hsq : (((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) ≤
      ((142 : ℝ) / 100) ^ (2 : ℕ) := by
    rw [half_neg_half_sq]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq

theorem mu_half_le : mu ((1 : ℝ) / 2) ≤ (17 : ℝ) / 25 := by
  have hμ : mu ((1 : ℝ) / 2) = (4 : ℝ) * ((1 / 2 : ℝ) ^ (-((1 : ℝ) / 2)) - (5 : ℝ) / 4) := by
    unfold mu
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    simp only [h1, h2]
    field_simp; ring
  have hval : (4 : ℝ) * ((142 : ℝ) / 100 - (5 : ℝ) / 4) = (17 : ℝ) / 25 := by norm_num
  rw [hμ]
  nlinarith [half_neg_half_le, hval]

theorem LambdaSharp_half_le (hB : Beta ≤ (2591 : ℝ) / 1000) :
    LambdaSharp ((1 : ℝ) / 2) ≤ (2814 : ℝ) / 1000 := by
  have ha : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
  have hBeta0 : (0 : ℝ) ≤ Beta :=
    le_trans (by norm_num : (0 : ℝ) ≤ 257 / 100) BetaBound.Beta_ge
  have hx := half_pow6_le
  set X := (932 : ℝ) / 1000
  set Y := X * (1 / 2)
  set Z := ((17 : ℝ) / 25) * (X * (1 / 4))
  have hy : ((1 : ℝ) / 2) ^ ((7 : ℝ) / 6) ≤ Y := by
    rw [rpow_seven_six ha]
    exact mul_le_mul hx (le_of_eq rfl) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by unfold X; norm_num)
  have hz : mu ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ ((13 : ℝ) / 6) ≤ Z := by
    have hpow : ((1 : ℝ) / 2) ^ ((13 : ℝ) / 6) ≤ X * (1 / 4) := by
      rw [rpow_thirteen_six ha, show ((1 : ℝ) / 2) ^ 2 = (1 : ℝ) / 4 by norm_num]
      exact mul_le_mul hx (le_of_eq rfl) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by unfold X; norm_num)
    have hmul := mul_le_mul mu_half_le hpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) (by norm_num : (0 : ℝ) ≤ 17 / 25)
    simpa [Z] using hmul
  have h1 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) * Beta ≤ X * ((2591 : ℝ) / 1000) :=
    mul_le_mul hx hB hBeta0 (by unfold X; norm_num)
  have h2 :
      (1 / 2) * ((1 : ℝ) / 2) ^ ((7 : ℝ) / 6) * ((3 : ℝ) / 7) * Beta ≤
        (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) := by
    have hmul := mul_le_mul hy hB hBeta0 (by unfold Y X; norm_num)
    nlinarith [hmul, show (0 : ℝ) ≤ (1 / 2) * ((3 : ℝ) / 7) from by norm_num]
  have h3 :
      mu ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ ((13 : ℝ) / 6) * ((27 : ℝ) / 91) * Beta ≤
        Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) := by
    have hmul := mul_le_mul hz hB hBeta0 (by unfold Z X; norm_num)
    nlinarith [hmul, show (0 : ℝ) ≤ (27 : ℝ) / 91 from by norm_num]
  have hrhs :
      X * ((2591 : ℝ) / 1000) + (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) +
          Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) ≤ (2814 : ℝ) / 1000 := by
    unfold X Y Z; norm_num
  have hex := LambdaSharp_expand ((1 : ℝ) / 2)
  calc LambdaSharp ((1 : ℝ) / 2)
      = _ := hex
    _ ≤ X * ((2591 : ℝ) / 1000) + (1 / 2) * Y * ((3 : ℝ) / 7) * ((2591 : ℝ) / 1000) +
          Z * ((27 : ℝ) / 91) * ((2591 : ℝ) / 1000) := by linarith [h1, h2, h3]
    _ ≤ (2814 : ℝ) / 1000 := hrhs

theorem LambdaSharpSum_half_le_Lammaj :
    LambdaSharpSum ((1 : ℝ) / 2) ≤ Lam1maj + Lam4maj := by
  unfold LambdaSharpSum
  rw [show LambdaSharp (1 - 1 / 2) = LambdaSharp (1 / 2) from by norm_num]
  unfold Lam1maj Lam4maj
  nlinarith [LambdaSharp_half_le LeanEhpD3.BetaBound.Beta_le]

/-! Unconditional majorant on `[1/5,1/2]`: `DeltaRoute2Mono.LambdaSharpSum_le_Lammaj_uncond`. -/

/-! ## Main gap theorem -/

theorem gapFlat_fifth_ge {B0 : ℝ}
    (hB : Beta ≤ (2591 : ℝ) / 1000)
    (hB0 : (727 : ℝ) / 100 ≤ B0) :
    (41 : ℝ) / 25 ≤ gapFlat B0 ((1 : ℝ) / 5) := by
  have h1 := LambdaSharp_one_fifth_le hB
  have h4 := LambdaSharp_four_fifths_le hB
  have hgap : gapFlat B0 ((1 : ℝ) / 5) =
      B0 - LambdaSharp ((1 : ℝ) / 5) - LambdaSharp ((4 : ℝ) / 5) := by
    unfold gapFlat
    norm_num
  rw [hgap]
  linarith [Lam_maj_gap_arith]

/-- Unconditional cut at `ε = 1/5`: `gapFlat B(1/6,1/2) (1/5) ≥ 41/25`. -/
theorem gapFlat_fifth_ge_B16 :
    (41 : ℝ) / 25 ≤ gapFlat B16 ((1 : ℝ) / 5) :=
  gapFlat_fifth_ge LeanEhpD3.BetaBound.Beta_le B16_ge

theorem gap_at_fifth_beats_U_cut :
    (41 : ℝ) / 25 ≤ gapFlat B16 ((1 : ℝ) / 5) :=
  gapFlat_fifth_ge_B16

end LeanEhpD3.DeltaRoute2
