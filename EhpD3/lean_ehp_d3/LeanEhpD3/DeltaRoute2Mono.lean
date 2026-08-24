import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaRoute2
import LeanEhpD3.DeltaRoute2Gap

/-!
# Route 2 — `Λ♯(ε)+Λ♯(1-ε)` on `[1/5,1/2]`

* polynomial factor `P(s,t)` in the derivative is positive on the rational box;
* endpoint cut `g(1/2) ≤ g(1/5)` by coefficient–Beta comparison;
* convexity of the symmetric sum and `g(ε) ≤ g(1/5)`.
-/

set_option maxHeartbeats 4000000

namespace LeanEhpD3.DeltaRoute2

open Real Set
open LeanEhpD3.BetaBound

/-! ## The polynomial factor `P(s,t)` -/

def route2DerivPoly (s t : ℝ) : ℝ :=
  42 * s ^ 9 * t ^ 9 + 81 * s ^ 9 - 64 * s ^ 8 * t ^ 4 + 81 * s ^ 8 * t -
    64 * s ^ 7 * t ^ 5 + 81 * s ^ 7 * t ^ 2 - 64 * s ^ 6 * t ^ 6 + 81 * s ^ 6 * t ^ 3 -
    64 * s ^ 5 * t ^ 7 + 54 * s ^ 5 * t ^ 4 - 64 * s ^ 4 * t ^ 8 + 54 * s ^ 4 * t ^ 5 +
    81 * s ^ 3 * t ^ 6 + 81 * s ^ 2 * t ^ 7 + 81 * s * t ^ 8 + 81 * t ^ 9

def route2DerivPolyPos (s t : ℝ) : ℝ :=
  42 * s ^ 9 * t ^ 9 + 81 * s ^ 9 + 81 * s ^ 8 * t + 81 * s ^ 7 * t ^ 2 +
    81 * s ^ 6 * t ^ 3 + 54 * s ^ 5 * t ^ 4 + 54 * s ^ 4 * t ^ 5 + 81 * s ^ 3 * t ^ 6 +
    81 * s ^ 2 * t ^ 7 + 81 * s * t ^ 8 + 81 * t ^ 9

def route2DerivPolyNeg (s t : ℝ) : ℝ :=
  64 * (s ^ 8 * t ^ 4 + s ^ 7 * t ^ 5 + s ^ 6 * t ^ 6 + s ^ 5 * t ^ 7 + s ^ 4 * t ^ 8)

theorem route2DerivPoly_eq (s t : ℝ) :
    route2DerivPoly s t = route2DerivPolyPos s t - route2DerivPolyNeg s t := by
  unfold route2DerivPoly route2DerivPolyPos route2DerivPolyNeg
  ring

noncomputable def sLo : ℝ := (764 : ℝ) / 1000
noncomputable def sHi : ℝ := (891 : ℝ) / 1000
noncomputable def tLo : ℝ := (890 : ℝ) / 1000
noncomputable def tHi : ℝ := (964 : ℝ) / 1000

noncomputable def sMid : ℝ := (331 : ℝ) / 400
noncomputable def tMid : ℝ := (927 : ℝ) / 1000

private lemma pow_mono_nat {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ ha hab n

theorem half_pow6_ge :
    tLo ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) := by
  have hL : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (1 : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hpow : ((890 : ℝ) / 1000) ^ (6 : ℕ) ≤ (((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) hpow

theorem half_pow6_le_sHi :
    ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) ≤ sHi := by
  have hL : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (1 : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hpow : (((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) ≤ ((891 : ℝ) / 1000) ^ (6 : ℕ) := by
    rw [hL]; norm_num
  have hsHi : (0 : ℝ) ≤ sHi := by unfold sHi; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) hsHi hpow

theorem one_fifth_pow6_ge_sLo :
    sLo ≤ ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) := by
  have hL : (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (1 : ℝ) / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    norm_num
  have hpow : ((764 : ℝ) / 1000) ^ (6 : ℕ) ≤ (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0)
    (Real.rpow_nonneg (by norm_num) _) hpow

theorem four_fifths_pow6_le_tHi :
    ((4 : ℝ) / 5) ^ ((1 : ℝ) / 6) ≤ tHi := four_fifths_pow6_le

theorem route2DerivPolyPos_mono {s₁ s₂ t₁ t₂ : ℝ}
    (hs0 : 0 ≤ s₁) (ht0 : 0 ≤ t₁) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    route2DerivPolyPos s₁ t₁ ≤ route2DerivPolyPos s₂ t₂ := by
  unfold route2DerivPolyPos
  have hs2nn : (0 : ℝ) ≤ s₂ := le_trans hs0 hs
  have ht2nn : (0 : ℝ) ≤ t₂ := le_trans ht0 ht
  have hs9 := pow_mono_nat hs0 hs 9
  have ht9 := pow_mono_nat ht0 ht 9
  have hs8 := pow_mono_nat hs0 hs 8
  have hs7 := pow_mono_nat hs0 hs 7
  have ht2p := pow_mono_nat ht0 ht 2
  have hs6 := pow_mono_nat hs0 hs 6
  have ht3 := pow_mono_nat ht0 ht 3
  have hs5 := pow_mono_nat hs0 hs 5
  have ht4 := pow_mono_nat ht0 ht 4
  have hs4 := pow_mono_nat hs0 hs 4
  have ht5 := pow_mono_nat ht0 ht 5
  have hs3 := pow_mono_nat hs0 hs 3
  have ht6 := pow_mono_nat ht0 ht 6
  have hs2p := pow_mono_nat hs0 hs 2
  have ht7 := pow_mono_nat ht0 ht 7
  have ht8 := pow_mono_nat ht0 ht 8
  have h3 :
      81 * s₁ ^ 8 * t₁ ≤ 81 * s₂ ^ 8 * t₂ := by
    calc
      81 * s₁ ^ 8 * t₁ ≤ 81 * s₂ ^ 8 * t₁ := by gcongr
      _ ≤ 81 * s₂ ^ 8 * t₂ := by gcongr
  have h10 :
      81 * s₁ * t₁ ^ 8 ≤ 81 * s₂ * t₂ ^ 8 := by
    calc
      81 * s₁ * t₁ ^ 8 ≤ 81 * s₂ * t₁ ^ 8 := by gcongr
      _ ≤ 81 * s₂ * t₂ ^ 8 := by gcongr
  nlinarith [mul_le_mul hs9 ht9 (pow_nonneg ht0 9) (pow_nonneg hs2nn 9),
    hs9, h3,
    mul_le_mul hs7 ht2p (pow_nonneg ht0 2) (pow_nonneg hs2nn 7),
    mul_le_mul hs6 ht3 (pow_nonneg ht0 3) (pow_nonneg hs2nn 6),
    mul_le_mul hs5 ht4 (pow_nonneg ht0 4) (pow_nonneg hs2nn 5),
    mul_le_mul hs4 ht5 (pow_nonneg ht0 5) (pow_nonneg hs2nn 4),
    mul_le_mul hs3 ht6 (pow_nonneg ht0 6) (pow_nonneg hs2nn 3),
    mul_le_mul hs2p ht7 (pow_nonneg ht0 7) (pow_nonneg hs2nn 2),
    h10,
    ht9]

theorem route2DerivPolyNeg_mono {s₁ s₂ t₁ t₂ : ℝ}
    (hs0 : 0 ≤ s₁) (ht0 : 0 ≤ t₁) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    route2DerivPolyNeg s₁ t₁ ≤ route2DerivPolyNeg s₂ t₂ := by
  unfold route2DerivPolyNeg
  have hs8 := pow_mono_nat hs0 hs 8
  have ht4 := pow_mono_nat ht0 ht 4
  have hs7 := pow_mono_nat hs0 hs 7
  have ht5 := pow_mono_nat ht0 ht 5
  have hs6 := pow_mono_nat hs0 hs 6
  have ht6 := pow_mono_nat ht0 ht 6
  have hs5 := pow_mono_nat hs0 hs 5
  have ht7 := pow_mono_nat ht0 ht 7
  have hs4 := pow_mono_nat hs0 hs 4
  have ht8 := pow_mono_nat ht0 ht 8
  have hs2nn : (0 : ℝ) ≤ s₂ := le_trans hs0 hs
  have ht2nn : (0 : ℝ) ≤ t₂ := le_trans ht0 ht
  nlinarith [mul_le_mul hs8 ht4 (pow_nonneg ht0 4) (pow_nonneg hs2nn 8),
    mul_le_mul hs7 ht5 (pow_nonneg ht0 5) (pow_nonneg hs2nn 7),
    mul_le_mul hs6 ht6 (pow_nonneg ht0 6) (pow_nonneg hs2nn 6),
    mul_le_mul hs5 ht7 (pow_nonneg ht0 7) (pow_nonneg hs2nn 5),
    mul_le_mul hs4 ht8 (pow_nonneg ht0 8) (pow_nonneg hs2nn 4)]

theorem route2DerivPoly_box_pos {s t : ℝ}
    (hs0 : sLo ≤ s) (hs1 : s ≤ sHi) (ht0 : tLo ≤ t) (ht1 : t ≤ tHi) :
    (0 : ℝ) < route2DerivPoly s t := by
  have hs00 : (0 : ℝ) ≤ sLo := by unfold sLo; norm_num
  have ht00 : (0 : ℝ) ≤ tLo := by unfold tLo; norm_num
  have hs0' : (0 : ℝ) ≤ s := le_trans hs00 hs0
  have ht0' : (0 : ℝ) ≤ t := le_trans ht00 ht0
  have hpos := route2DerivPolyPos_mono hs00 ht00 hs0 ht0
  have hneg := route2DerivPolyNeg_mono hs0' ht0' hs1 ht1
  have hpos' : route2DerivPolyPos sLo tLo ≤ route2DerivPolyPos s t := hpos
  have hval : (0 : ℝ) < route2DerivPolyPos sLo tLo - route2DerivPolyNeg sHi tHi := by
    unfold route2DerivPolyPos route2DerivPolyNeg sLo tLo sHi tHi
    norm_num
  rw [route2DerivPoly_eq]
  linarith [hpos', hneg, hval]

theorem eps_pow6_ge_sLo {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) : sLo ≤ ε ^ ((1 : ℝ) / 6) := by
  have hmono : ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) ≤ ε ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by norm_num) hε0 (by norm_num)
  exact le_trans one_fifth_pow6_ge_sLo hmono

theorem eps_pow6_le_sHi {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ (1 : ℝ) / 2) :
    ε ^ ((1 : ℝ) / 6) ≤ sHi := by
  have hεpos : (0 : ℝ) ≤ ε := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 5) hε0
  have hmono : ε ^ ((1 : ℝ) / 6) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow hεpos hε1 (by norm_num)
  exact hmono.trans half_pow6_le_sHi

theorem one_sub_eps_pow6_ge_tLo {ε : ℝ} (hε1 : ε ≤ (1 : ℝ) / 2) :
    tLo ≤ (1 - ε) ^ ((1 : ℝ) / 6) := by
  have h1ε : (1 : ℝ) / 2 ≤ 1 - ε := by linarith
  have hmono : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) ≤ (1 - ε) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by norm_num) h1ε (by norm_num)
  exact le_trans half_pow6_ge hmono

theorem one_sub_eps_pow6_le_tHi {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ (1 : ℝ) / 2) :
    (1 - ε) ^ ((1 : ℝ) / 6) ≤ tHi := by
  have h1ε : 1 - ε ≤ (4 : ℝ) / 5 := by linarith
  have h1εpos : (0 : ℝ) ≤ 1 - ε := by linarith
  have hmono : (1 - ε) ^ ((1 : ℝ) / 6) ≤ ((4 : ℝ) / 5) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow h1εpos h1ε (by norm_num)
  exact hmono.trans four_fifths_pow6_le_tHi

theorem eps_st_le {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ (1 : ℝ) / 2) :
    ε ^ ((1 : ℝ) / 6) ≤ (1 - ε) ^ ((1 : ℝ) / 6) := by
  have hεpos : (0 : ℝ) ≤ ε := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 5) hε0
  have hpow : ε ≤ 1 - ε := by linarith
  exact Real.rpow_le_rpow hεpos hpow (by norm_num)

theorem route2DerivPoly_on_window_pos {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ (1 / 2)) :
    (0 : ℝ) < route2DerivPoly (ε ^ ((1 : ℝ) / 6)) ((1 - ε) ^ ((1 : ℝ) / 6)) :=
  route2DerivPoly_box_pos (eps_pow6_ge_sLo hε0) (eps_pow6_le_sHi hε0 hε1)
    (one_sub_eps_pow6_ge_tLo hε1) (one_sub_eps_pow6_le_tHi hε0 hε1)

/-! ## Coefficient bounds and `g(1/2) ≤ g(1/5)` -/

noncomputable def LambdaSharpBetaCoeff (a : ℝ) : ℝ :=
  a ^ ((1 : ℝ) / 6) + (1 / 2) * a ^ ((7 : ℝ) / 6) * ((3 : ℝ) / 7) +
    mu a * a ^ ((13 : ℝ) / 6) * ((27 : ℝ) / 91)

noncomputable def LambdaSharpBetaCoeffSum (ε : ℝ) : ℝ :=
  LambdaSharpBetaCoeff ε + LambdaSharpBetaCoeff (1 - ε)

theorem LambdaSharp_eq_coeff_mul_Beta (a : ℝ) :
    LambdaSharp a = LambdaSharpBetaCoeff a * Beta := by
  rw [LambdaSharp_expand]
  simp only [LambdaSharpBetaCoeff, Beta32, Beta52]
  ring

theorem LambdaSharpSum_eq_Beta_mul_coeffSum (ε : ℝ) :
    LambdaSharpSum ε = Beta * LambdaSharpBetaCoeffSum ε := by
  unfold LambdaSharpSum LambdaSharpBetaCoeffSum
  rw [LambdaSharp_eq_coeff_mul_Beta, LambdaSharp_eq_coeff_mul_Beta]
  ring

theorem four_fifths_neg_half_ge :
    (27950849 : ℝ) / 25000000 ≤ ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) := by
  have hsq : ((27950849 : ℝ) / 25000000) ^ (2 : ℕ) ≤ (5 : ℝ) / 4 := by
    norm_num [div_pow, mul_pow]
  have hr : (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) = (5 : ℝ) / 4 := four_fifths_neg_half_sq
  have hpos : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_nonneg (by norm_num) _
  have hsq' : ((27950849 : ℝ) / 25000000) ^ (2 : ℕ) ≤
      (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) := by rwa [hr]
  exact le_of_pow_le_pow_left₀ (by norm_num) hpos hsq'

theorem one_fifth_neg_half_ge :
    (223606 : ℝ) / 100000 ≤ ((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) := by
  have hsq : ((223606 : ℝ) / 100000) ^ (2 : ℕ) ≤ (5 : ℝ) := by norm_num
  have hr : (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) = (5 : ℝ) := one_fifth_neg_half_sq
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_nonneg (by norm_num) _
  have hsq' : ((223606 : ℝ) / 100000) ^ (2 : ℕ) ≤
      (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2))) ^ (2 : ℕ) := by rwa [hr]
  exact le_of_pow_le_pow_left₀ (by norm_num) hpos hsq'

theorem mu_one_fifth_ge : (450849 : ℝ) / 1000000 ≤ mu ((1 : ℝ) / 5) := by
  have hμ : mu ((1 : ℝ) / 5) =
      (25 : ℝ) * (((4 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) - (11 : ℝ) / 10) := by
    unfold mu
    have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    have h2 : ((1 : ℝ) / 5) ^ 2 = (1 : ℝ) / 25 := by norm_num
    simp only [h1, h2]; field_simp; ring
  rw [hμ]
  nlinarith [four_fifths_neg_half_ge]

theorem mu_four_fifths_ge : (1504 : ℝ) / 1152 ≤ mu ((4 : ℝ) / 5) := by
  have hμ : mu ((4 : ℝ) / 5) =
      ((25 : ℝ) / 16) * (((1 : ℝ) / 5) ^ (-((1 : ℝ) / 2)) - (7 : ℝ) / 5) := by
    unfold mu
    have h1 : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    have h2 : ((4 : ℝ) / 5) ^ 2 = (16 : ℝ) / 25 := by norm_num
    simp only [h1, h2]; field_simp; ring
  rw [hμ]
  nlinarith [one_fifth_neg_half_ge]

theorem one_fifth_pow6_ge :
    ((764 : ℝ) / 1000) ≤ ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) := one_fifth_pow6_ge_sLo

theorem one_fifth_pow6_ge_coeff :
    ((7645 : ℝ) / 10000) ≤ ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) := by
  have hL : (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (1 : ℝ) / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    norm_num
  have hpow : ((7645 : ℝ) / 10000) ^ (6 : ℕ) ≤ (((1 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) hpow

theorem four_fifths_pow6_ge :
    ((9634 : ℝ) / 10000) ≤ ((4 : ℝ) / 5) ^ ((1 : ℝ) / 6) := by
  have hL : (((4 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = (4 : ℝ) / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    norm_num
  have hpow : ((9634 : ℝ) / 10000) ^ (6 : ℕ) ≤ (((4 : ℝ) / 5) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [hL]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _) hpow

theorem half_pow6_ub :
    ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) ≤ (891 : ℝ) / 1000 := half_pow6_le_sHi

theorem LambdaSharpBetaCoeff_one_fifth_ge :
    (112117 : ℝ) / 140000 ≤ LambdaSharpBetaCoeff ((1 : ℝ) / 5) := by
  unfold LambdaSharpBetaCoeff
  have hx := one_fifth_pow6_ge_coeff
  have hμ := mu_one_fifth_ge
  have hx0 : (0 : ℝ) ≤ ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by norm_num) _
  have hy : ((7645 : ℝ) / 10000) * (1 / 5) ≤ ((1 : ℝ) / 5) ^ ((7 : ℝ) / 6) := by
    rw [rpow_seven_six (by norm_num : (0 : ℝ) < 1 / 5)]
    exact mul_le_mul hx (le_of_eq rfl) (by norm_num) hx0
  have hz :
      (450849 : ℝ) / 1000000 * ((7645 : ℝ) / 10000) * (1 / 25) ≤
        mu ((1 : ℝ) / 5) * ((1 : ℝ) / 5) ^ ((13 : ℝ) / 6) := by
    rw [rpow_thirteen_six (by norm_num : (0 : ℝ) < 1 / 5),
      show ((1 : ℝ) / 5) ^ 2 = (1 : ℝ) / 25 by norm_num]
    nlinarith [hx, hμ, show (0 : ℝ) ≤ (27 : ℝ) / 91 from by norm_num]
  have hrhs : (112117 : ℝ) / 140000 ≤
      (7645 : ℝ) / 10000 + (1 / 2) * ((7645 : ℝ) / 10000 * (1 / 5)) * ((3 : ℝ) / 7) +
        (450849 : ℝ) / 1000000 * ((7645 : ℝ) / 10000 * (1 / 25)) * ((27 : ℝ) / 91) := by norm_num
  nlinarith [hx, hy, hz, hrhs, show (0 : ℝ) ≤ (3 : ℝ) / 7 from by norm_num,
    show (0 : ℝ) ≤ (27 : ℝ) / 91 from by norm_num]

theorem LambdaSharpBetaCoeff_four_fifths_ge :
    (4975821 : ℝ) / 3640000 ≤ LambdaSharpBetaCoeff ((4 : ℝ) / 5) := by
  unfold LambdaSharpBetaCoeff
  have hx := four_fifths_pow6_ge
  have hμ := mu_four_fifths_ge
  have hx0 : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by norm_num) _
  have hy : ((9634 : ℝ) / 10000) * (4 / 5) ≤ ((4 : ℝ) / 5) ^ ((7 : ℝ) / 6) := by
    rw [rpow_seven_six (by norm_num : (0 : ℝ) < 4 / 5)]
    exact mul_le_mul hx (le_of_eq rfl) (by norm_num) hx0
  have hz :
      (1504 : ℝ) / 1152 * ((9634 : ℝ) / 10000) * (16 / 25) ≤
        mu ((4 : ℝ) / 5) * ((4 : ℝ) / 5) ^ ((13 : ℝ) / 6) := by
    rw [rpow_thirteen_six (by norm_num : (0 : ℝ) < 4 / 5),
      show ((4 : ℝ) / 5) ^ 2 = (16 : ℝ) / 25 by norm_num]
    nlinarith [hx, hμ, show (0 : ℝ) ≤ 1504 / 1152 from by norm_num]
  have hrhs : (4975821 : ℝ) / 3640000 ≤
      (9634 : ℝ) / 10000 + (1 / 2) * ((9634 : ℝ) / 10000 * (4 / 5)) * ((3 : ℝ) / 7) +
        (1504 : ℝ) / 1152 * ((9634 : ℝ) / 10000 * (16 / 25)) * ((27 : ℝ) / 91) := by norm_num
  nlinarith [hx, hy, hz, hrhs, show (0 : ℝ) ≤ (3 : ℝ) / 7 from by norm_num,
    show (0 : ℝ) ≤ (27 : ℝ) / 91 from by norm_num]

theorem LambdaSharpBetaCoeff_half_le :
    LambdaSharpBetaCoeff ((1 : ℝ) / 2) ≤ (4692897 : ℝ) / 4550000 := by
  unfold LambdaSharpBetaCoeff
  have hx := half_pow6_ub
  have hμ := mu_half_le
  have hx0 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (by norm_num) _
  have hy : ((1 : ℝ) / 2) ^ ((7 : ℝ) / 6) ≤ (891 : ℝ) / 1000 * (1 / 2) := by
    rw [rpow_seven_six (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [hx, show (0 : ℝ) ≤ (1 / 2 : ℝ) from by norm_num, hx0]
  have hz :
      mu ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ ((13 : ℝ) / 6) ≤
        (17 : ℝ) / 25 * ((891 : ℝ) / 1000) * (1 / 4) := by
    rw [rpow_thirteen_six (by norm_num : (0 : ℝ) < 1 / 2),
      show ((1 : ℝ) / 2) ^ 2 = (1 : ℝ) / 4 by norm_num]
    nlinarith [hx, hμ, show (0 : ℝ) ≤ 17 / 25 from by norm_num]
  nlinarith [hx, hy, hz, show (0 : ℝ) ≤ (3 : ℝ) / 7 from by norm_num,
    show (0 : ℝ) ≤ (27 : ℝ) / 91 from by norm_num]

theorem LambdaSharpBetaCoeff_sum_fifth_ge :
    (7890159 : ℝ) / 3640000 ≤
      LambdaSharpBetaCoeff ((1 : ℝ) / 5) + LambdaSharpBetaCoeff ((4 : ℝ) / 5) := by
  linarith [LambdaSharpBetaCoeff_one_fifth_ge, LambdaSharpBetaCoeff_four_fifths_ge]

theorem two_mul_LambdaSharpBetaCoeff_half_le :
    2 * LambdaSharpBetaCoeff ((1 : ℝ) / 2) ≤ (9385794 : ℝ) / 4550000 := by
  linarith [LambdaSharpBetaCoeff_half_le]

theorem LambdaSharpSum_half_le_fifth :
    LambdaSharpSum ((1 : ℝ) / 2) ≤ LambdaSharpSum ((1 : ℝ) / 5) := by
  rw [LambdaSharpSum_eq_Beta_mul_coeffSum, LambdaSharpSum_eq_Beta_mul_coeffSum]
  apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num : (0 : ℝ) ≤ 257 / 100) Beta_ge)
  unfold LambdaSharpBetaCoeffSum
  linarith [LambdaSharpBetaCoeff_sum_fifth_ge, two_mul_LambdaSharpBetaCoeff_half_le]

/-! ## Second derivative polynomial (convexity of the symmetric sum) -/

def route2SecondDerivPoly (s t : ℝ) : ℝ :=
  -135 * s ^ 21 * t ^ 4 + 1458 * s ^ 16 - 51 * s ^ 15 * t ^ 10 - 505 * s ^ 15 * t ^ 4 -
    270 * s ^ 12 * t ^ 4 + 84 * s ^ 10 * t ^ 15 + 324 * s ^ 10 * t ^ 6 + 324 * s ^ 6 * t ^ 10 -
    640 * s ^ 4 * t ^ 15 - 270 * s ^ 4 * t ^ 12 + 1458 * t ^ 16

def route2SecondDerivPolyPos (s t : ℝ) : ℝ :=
  1458 * s ^ 16 + 84 * s ^ 10 * t ^ 15 + 324 * s ^ 10 * t ^ 6 + 324 * s ^ 6 * t ^ 10 + 1458 * t ^ 16

def route2SecondDerivPolyNeg (s t : ℝ) : ℝ :=
  135 * s ^ 21 * t ^ 4 + 51 * s ^ 15 * t ^ 10 + 505 * s ^ 15 * t ^ 4 + 270 * s ^ 12 * t ^ 4 +
    640 * s ^ 4 * t ^ 15 + 270 * s ^ 4 * t ^ 12

theorem route2SecondDerivPoly_eq (s t : ℝ) :
    route2SecondDerivPoly s t =
      route2SecondDerivPolyPos s t - route2SecondDerivPolyNeg s t := by
  unfold route2SecondDerivPoly route2SecondDerivPolyPos route2SecondDerivPolyNeg
  ring

theorem route2SecondDerivPolyPos_mono {s₁ s₂ t₁ t₂ : ℝ}
    (hs0 : 0 ≤ s₁) (ht0 : 0 ≤ t₁) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    route2SecondDerivPolyPos s₁ t₁ ≤ route2SecondDerivPolyPos s₂ t₂ := by
  unfold route2SecondDerivPolyPos
  have hs16 := pow_mono_nat hs0 hs 16
  have hs10 := pow_mono_nat hs0 hs 10
  have ht15 := pow_mono_nat ht0 ht 15
  have ht6 := pow_mono_nat ht0 ht 6
  have ht10 := pow_mono_nat ht0 ht 10
  have ht16 := pow_mono_nat ht0 ht 16
  have hs6 := pow_mono_nat hs0 hs 6
  have hs2nn : (0 : ℝ) ≤ s₂ := le_trans hs0 hs
  have ht2nn : (0 : ℝ) ≤ t₂ := le_trans ht0 ht
  have h1 :
      84 * s₁ ^ 10 * t₁ ^ 15 ≤ 84 * s₂ ^ 10 * t₂ ^ 15 := by
    calc
      84 * s₁ ^ 10 * t₁ ^ 15 ≤ 84 * s₂ ^ 10 * t₁ ^ 15 := by gcongr
      _ ≤ 84 * s₂ ^ 10 * t₂ ^ 15 := by gcongr
  have h2 :
      324 * s₁ ^ 10 * t₁ ^ 6 ≤ 324 * s₂ ^ 10 * t₂ ^ 6 := by
    calc
      324 * s₁ ^ 10 * t₁ ^ 6 ≤ 324 * s₂ ^ 10 * t₁ ^ 6 := by gcongr
      _ ≤ 324 * s₂ ^ 10 * t₂ ^ 6 := by gcongr
  have h3 :
      324 * s₁ ^ 6 * t₁ ^ 10 ≤ 324 * s₂ ^ 6 * t₂ ^ 10 := by
    calc
      324 * s₁ ^ 6 * t₁ ^ 10 ≤ 324 * s₂ ^ 6 * t₁ ^ 10 := by gcongr
      _ ≤ 324 * s₂ ^ 6 * t₂ ^ 10 := by gcongr
  nlinarith [hs16, h1, h2, h3, ht16,
    mul_le_mul hs10 ht6 (pow_nonneg ht0 6) (pow_nonneg hs2nn 10),
    mul_le_mul hs6 ht10 (pow_nonneg ht0 10) (pow_nonneg hs2nn 6)]

theorem route2SecondDerivPolyNeg_mono {s₁ s₂ t₁ t₂ : ℝ}
    (hs0 : 0 ≤ s₁) (ht0 : 0 ≤ t₁) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    route2SecondDerivPolyNeg s₁ t₁ ≤ route2SecondDerivPolyNeg s₂ t₂ := by
  unfold route2SecondDerivPolyNeg
  have hs21 := pow_mono_nat hs0 hs 21
  have ht4 := pow_mono_nat ht0 ht 4
  have hs15 := pow_mono_nat hs0 hs 15
  have ht10 := pow_mono_nat ht0 ht 10
  have ht4' := pow_mono_nat ht0 ht 4
  have hs12 := pow_mono_nat hs0 hs 12
  have hs4 := pow_mono_nat hs0 hs 4
  have ht15 := pow_mono_nat ht0 ht 15
  have ht12 := pow_mono_nat ht0 ht 12
  have hs2nn : (0 : ℝ) ≤ s₂ := le_trans hs0 hs
  have ht2nn : (0 : ℝ) ≤ t₂ := le_trans ht0 ht
  have h1 :
      135 * s₁ ^ 21 * t₁ ^ 4 ≤ 135 * s₂ ^ 21 * t₂ ^ 4 := by
    calc
      135 * s₁ ^ 21 * t₁ ^ 4 ≤ 135 * s₂ ^ 21 * t₁ ^ 4 := by gcongr
      _ ≤ 135 * s₂ ^ 21 * t₂ ^ 4 := by gcongr
  have h2 :
      51 * s₁ ^ 15 * t₁ ^ 10 ≤ 51 * s₂ ^ 15 * t₂ ^ 10 := by
    calc
      51 * s₁ ^ 15 * t₁ ^ 10 ≤ 51 * s₂ ^ 15 * t₁ ^ 10 := by gcongr
      _ ≤ 51 * s₂ ^ 15 * t₂ ^ 10 := by gcongr
  have h3 :
      505 * s₁ ^ 15 * t₁ ^ 4 ≤ 505 * s₂ ^ 15 * t₂ ^ 4 := by
    calc
      505 * s₁ ^ 15 * t₁ ^ 4 ≤ 505 * s₂ ^ 15 * t₁ ^ 4 := by gcongr
      _ ≤ 505 * s₂ ^ 15 * t₂ ^ 4 := by gcongr
  have h4 :
      640 * s₁ ^ 4 * t₁ ^ 15 ≤ 640 * s₂ ^ 4 * t₂ ^ 15 := by
    calc
      640 * s₁ ^ 4 * t₁ ^ 15 ≤ 640 * s₂ ^ 4 * t₁ ^ 15 := by gcongr
      _ ≤ 640 * s₂ ^ 4 * t₂ ^ 15 := by gcongr
  have h5 :
      270 * s₁ ^ 4 * t₁ ^ 12 ≤ 270 * s₂ ^ 4 * t₂ ^ 12 := by
    calc
      270 * s₁ ^ 4 * t₁ ^ 12 ≤ 270 * s₂ ^ 4 * t₁ ^ 12 := by gcongr
      _ ≤ 270 * s₂ ^ 4 * t₂ ^ 12 := by gcongr
  nlinarith [h1, h2, h3,
    mul_le_mul hs12 ht4' (pow_nonneg ht0 4) (pow_nonneg hs2nn 12),
    h4, h5]

theorem route2SecondDerivPoly_corner_pos :
    (0 : ℝ) < route2SecondDerivPoly sLo tLo := by
  rw [route2SecondDerivPoly_eq]
  unfold route2SecondDerivPolyPos route2SecondDerivPolyNeg sLo tLo
  norm_num

private theorem route2SecondDerivPoly_ll_pos {s t : ℝ}
    (hs0 : sLo ≤ s) (hs1 : s ≤ sMid) (ht0 : tLo ≤ t) (ht1 : t ≤ tMid) :
    (0 : ℝ) < route2SecondDerivPoly s t := by
  rw [route2SecondDerivPoly_eq]
  have hs00 : (0 : ℝ) ≤ sLo := by unfold sLo; norm_num
  have ht00 : (0 : ℝ) ≤ tLo := by unfold tLo; norm_num
  have hs0' : (0 : ℝ) ≤ s := le_trans hs00 hs0
  have ht0' : (0 : ℝ) ≤ t := le_trans ht00 ht0
  have hp : route2SecondDerivPolyPos sLo tLo ≤ route2SecondDerivPolyPos s t :=
    route2SecondDerivPolyPos_mono hs00 ht00 hs0 ht0
  have hn : route2SecondDerivPolyNeg s t ≤ route2SecondDerivPolyNeg sMid tMid :=
    route2SecondDerivPolyNeg_mono hs0' ht0' hs1 ht1
  have hval : (0 : ℝ) < route2SecondDerivPolyPos sLo tLo - route2SecondDerivPolyNeg sMid tMid := by
    unfold route2SecondDerivPolyPos route2SecondDerivPolyNeg sLo tLo sMid tMid
    norm_num
  linarith [hp, hn, hval]

private theorem route2SecondDerivPoly_lh_pos {s t : ℝ}
    (hs0 : sLo ≤ s) (hs1 : s ≤ sMid) (ht0 : tMid ≤ t) (ht1 : t ≤ tHi) :
    (0 : ℝ) < route2SecondDerivPoly s t := by
  rw [route2SecondDerivPoly_eq]
  have hs00 : (0 : ℝ) ≤ sLo := by unfold sLo; norm_num
  have ht00 : (0 : ℝ) ≤ tMid := by unfold tMid; norm_num
  have hs0' : (0 : ℝ) ≤ s := le_trans hs00 hs0
  have ht0' : (0 : ℝ) ≤ t := le_trans ht00 ht0
  have hp : route2SecondDerivPolyPos sLo tMid ≤ route2SecondDerivPolyPos s t :=
    route2SecondDerivPolyPos_mono hs00 ht00 hs0 ht0
  have hn : route2SecondDerivPolyNeg s t ≤ route2SecondDerivPolyNeg sMid tHi :=
    route2SecondDerivPolyNeg_mono hs0' ht0' hs1 ht1
  have hval : (0 : ℝ) < route2SecondDerivPolyPos sLo tMid - route2SecondDerivPolyNeg sMid tHi := by
    unfold route2SecondDerivPolyPos route2SecondDerivPolyNeg sLo tMid sMid tHi
    norm_num
  linarith [hp, hn, hval]

private theorem route2SecondDerivPoly_hl_pos {s t : ℝ}
    (hs0 : sMid ≤ s) (hs1 : s ≤ sHi) (ht0 : tLo ≤ t) (ht1 : t ≤ tMid) :
    (0 : ℝ) < route2SecondDerivPoly s t := by
  rw [route2SecondDerivPoly_eq]
  have hs00 : (0 : ℝ) ≤ sMid := by unfold sMid; norm_num
  have ht00 : (0 : ℝ) ≤ tLo := by unfold tLo; norm_num
  have hs0' : (0 : ℝ) ≤ s := le_trans hs00 hs0
  have ht0' : (0 : ℝ) ≤ t := le_trans ht00 ht0
  have hp : route2SecondDerivPolyPos sMid tLo ≤ route2SecondDerivPolyPos s t :=
    route2SecondDerivPolyPos_mono hs00 ht00 hs0 ht0
  have hn : route2SecondDerivPolyNeg s t ≤ route2SecondDerivPolyNeg sHi tMid :=
    route2SecondDerivPolyNeg_mono hs0' ht0' hs1 ht1
  have hval : (0 : ℝ) < route2SecondDerivPolyPos sMid tLo - route2SecondDerivPolyNeg sHi tMid := by
    unfold route2SecondDerivPolyPos route2SecondDerivPolyNeg sMid tLo sHi tMid
    norm_num
  linarith [hp, hn, hval]

private theorem route2SecondDerivPoly_hh_pos {s t : ℝ}
    (hs0 : sMid ≤ s) (hs1 : s ≤ sHi) (ht0 : tMid ≤ t) (ht1 : t ≤ tHi) :
    (0 : ℝ) < route2SecondDerivPoly s t := by
  rw [route2SecondDerivPoly_eq]
  have hs00 : (0 : ℝ) ≤ sMid := by unfold sMid; norm_num
  have ht00 : (0 : ℝ) ≤ tMid := by unfold tMid; norm_num
  have hs0' : (0 : ℝ) ≤ s := le_trans hs00 hs0
  have ht0' : (0 : ℝ) ≤ t := le_trans ht00 ht0
  have hp : route2SecondDerivPolyPos sMid tMid ≤ route2SecondDerivPolyPos s t :=
    route2SecondDerivPolyPos_mono hs00 ht00 hs0 ht0
  have hn : route2SecondDerivPolyNeg s t ≤ route2SecondDerivPolyNeg sHi tHi :=
    route2SecondDerivPolyNeg_mono hs0' ht0' hs1 ht1
  have hval : (0 : ℝ) < route2SecondDerivPolyPos sMid tMid - route2SecondDerivPolyNeg sHi tHi := by
    unfold route2SecondDerivPolyPos route2SecondDerivPolyNeg sMid tMid sHi tHi
    norm_num
  linarith [hp, hn, hval]

theorem route2SecondDerivPoly_box_pos {s t : ℝ}
    (hs0 : sLo ≤ s) (hs1 : s ≤ sHi) (ht0 : tLo ≤ t) (ht1 : t ≤ tHi) :
    (0 : ℝ) < route2SecondDerivPoly s t := by
  by_cases hsm : s ≤ sMid
  · by_cases htm : t ≤ tMid
    · exact route2SecondDerivPoly_ll_pos hs0 hsm ht0 htm
    · exact route2SecondDerivPoly_lh_pos hs0 hsm (le_of_not_ge htm) ht1
  · by_cases htm : t ≤ tMid
    · exact route2SecondDerivPoly_hl_pos (le_of_not_ge hsm) hs1 ht0 htm
    · exact route2SecondDerivPoly_hh_pos (le_of_not_ge hsm) hs1 (le_of_not_ge htm) ht1

theorem route2SecondDerivPoly_window_pos {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (0 : ℝ) < route2SecondDerivPoly (ε ^ ((1 : ℝ) / 6)) ((1 - ε) ^ ((1 : ℝ) / 6)) :=
  route2SecondDerivPoly_box_pos (eps_pow6_ge_sLo hε0) (eps_pow6_le_sHi hε0 hε1)
    (one_sub_eps_pow6_ge_tLo hε1) (one_sub_eps_pow6_le_tHi hε0 hε1)

/-! ## Differentiability and convexity -/

private theorem one_sub_pos_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 2)) :
    (0 : ℝ) < 1 - ε := by
  rcases hε with ⟨hε0, hε1⟩
  linarith

private theorem eps_pos_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 2)) :
    (0 : ℝ) < ε := by
  rcases hε with ⟨hε0, hε1⟩
  linarith

theorem differentiableAt_mu {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    DifferentiableAt ℝ mu a := by
  unfold mu
  have h1a : 0 < 1 - a := by linarith
  have h1a' : (1 - a) ≠ 0 := ne_of_gt h1a
  have ha' : a ≠ 0 := ne_of_gt ha
  have hnum : DifferentiableAt ℝ (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 2) - 1 - x / 2) a := by
    have hsub : DifferentiableAt ℝ (fun x : ℝ => 1 - x) a :=
      DifferentiableAt.const_sub differentiableAt_id 1
    have hrpow : DifferentiableAt ℝ (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 2)) a :=
      DifferentiableAt.rpow_const hsub (Or.inl h1a')
    have hhalf : DifferentiableAt ℝ (fun x : ℝ => x / 2) a := differentiableAt_id.div_const 2
    exact hrpow.sub_const 1 |>.sub hhalf
  refine DifferentiableAt.div hnum (DifferentiableAt.pow differentiableAt_id 2) (pow_ne_zero 2 ha')

theorem differentiableAt_LambdaSharpBetaCoeff {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    DifferentiableAt ℝ LambdaSharpBetaCoeff a := by
  unfold LambdaSharpBetaCoeff
  have hr1 : DifferentiableAt ℝ (fun x : ℝ => x ^ ((1 : ℝ) / 6)) a :=
    DifferentiableAt.rpow_const differentiableAt_id (Or.inl ha.ne')
  have hr7 : DifferentiableAt ℝ (fun x : ℝ => x ^ ((7 : ℝ) / 6)) a :=
    DifferentiableAt.rpow_const differentiableAt_id (Or.inl ha.ne')
  have hr13 : DifferentiableAt ℝ (fun x : ℝ => x ^ ((13 : ℝ) / 6)) a :=
    DifferentiableAt.rpow_const differentiableAt_id (Or.inl ha.ne')
  have hμ : DifferentiableAt ℝ mu a := differentiableAt_mu ha ha1
  exact hr1.add ((hr7.const_mul _).mul_const _) |>.add ((hμ.mul hr13).mul_const _)

theorem differentiableAt_LambdaSharpBetaCoeffSum {ε : ℝ} (hε : ε ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 2)) :
    DifferentiableAt ℝ LambdaSharpBetaCoeffSum ε := by
  unfold LambdaSharpBetaCoeffSum
  have hεpos := eps_pos_of_mem_Ioo hε
  have h1εpos := one_sub_pos_of_mem_Ioo hε
  exact (differentiableAt_LambdaSharpBetaCoeff hεpos (by linarith [hε.2])).add
    ((differentiableAt_LambdaSharpBetaCoeff h1εpos (by linarith [hε.1])).comp ε
      (DifferentiableAt.const_sub differentiableAt_id 1))

theorem differentiableAt_LambdaSharpSum {ε : ℝ} (hε : ε ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 2)) :
    DifferentiableAt ℝ LambdaSharpSum ε := by
  have h := (differentiableAt_LambdaSharpBetaCoeffSum hε).const_mul Beta
  have h_eq : (fun y : ℝ => Beta * LambdaSharpBetaCoeffSum y) =ᶠ[nhds ε] LambdaSharpSum := by
    have h_open : Set.Ioo ((1 : ℝ) / 5) (1 / 2) ∈ nhds ε :=
      IsOpen.mem_nhds isOpen_Ioo hε
    filter_upwards [h_open] with x hx
    simp [LambdaSharpSum_eq_Beta_mul_coeffSum]
  exact h.congr_of_eventuallyEq h_eq.symm

private theorem Icc_fifth_half_subset_Ioo : Set.Icc ((1 : ℝ) / 5) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem continuousOn_mu : ContinuousOn mu (Set.Ioo (0 : ℝ) 1) := by
  unfold mu
  refine ContinuousOn.div ?_ (continuousOn_id.pow 2) ?_
  · have hsub' : ContinuousOn (fun x : ℝ => 1 - x) (Set.Ioo (0 : ℝ) 1) :=
      ContinuousOn.sub continuousOn_const continuousOn_id
    have h1 : ContinuousOn (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) :=
      ContinuousOn.rpow_const hsub' fun x hx => Or.inl (by
        have : x < 1 := hx.2
        linarith)
    have hdiv2 : ContinuousOn (fun x : ℝ => x / 2) (Set.Ioo (0 : ℝ) 1) :=
      ContinuousOn.div continuousOn_id
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioo (0 : ℝ) 1))
        (fun _ _ => by norm_num)
    exact (ContinuousOn.sub (ContinuousOn.sub h1 continuousOn_const) hdiv2)
  · intro x hx; exact pow_ne_zero 2 (ne_of_gt hx.1)

theorem continuousOn_LambdaSharpBetaCoeff :
    ContinuousOn LambdaSharpBetaCoeff (Set.Ioo (0 : ℝ) 1) := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 := Set.Subset.rfl
  unfold LambdaSharpBetaCoeff
  have h_rpow6 : ContinuousOn (fun x : ℝ => x ^ ((1 : ℝ) / 6)) (Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.rpow_const (continuousOn_id.mono hsub) fun x hx => Or.inr (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 6)
  have h_rpow7 : ContinuousOn (fun x : ℝ => x ^ ((7 : ℝ) / 6)) (Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.rpow_const (continuousOn_id.mono hsub) fun x hx => Or.inr (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 6)
  have h_rpow13 : ContinuousOn (fun x : ℝ => x ^ ((13 : ℝ) / 6)) (Set.Ioo (0 : ℝ) 1) :=
    ContinuousOn.rpow_const (continuousOn_id.mono hsub) fun x hx => Or.inr (by norm_num : (0 : ℝ) ≤ (13 : ℝ) / 6)
  have h_term2 : ContinuousOn (fun x : ℝ => (1/2 : ℝ) * x ^ ((7 : ℝ) / 6) * ((3 : ℝ) / 7)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.mul (continuousOn_const.mul h_rpow7) continuousOn_const
  have h_term3 : ContinuousOn (fun x : ℝ => mu x * x ^ ((13 : ℝ) / 6) * ((27 : ℝ) / 91)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_mu h_rpow13) continuousOn_const
  refine ContinuousOn.add (ContinuousOn.add h_rpow6 h_term2) h_term3

theorem continuousOn_LambdaSharpBetaCoeffSum :
    ContinuousOn LambdaSharpBetaCoeffSum (Set.Icc ((1 : ℝ) / 5) (1 / 2)) := by
  unfold LambdaSharpBetaCoeffSum
  refine ContinuousOn.add (continuousOn_LambdaSharpBetaCoeff.mono Icc_fifth_half_subset_Ioo) ?_
  have hsub : ContinuousOn (fun x : ℝ => 1 - x) (Set.Icc ((1 : ℝ) / 5) (1 / 2)) :=
    ContinuousOn.sub continuousOn_const continuousOn_id
  have htarget : ∀ x ∈ Set.Icc ((1 : ℝ) / 5) (1 / 2), 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ContinuousOn.comp continuousOn_LambdaSharpBetaCoeff hsub htarget

theorem LambdaSharpSum_continuousOn :
    ContinuousOn LambdaSharpSum (Set.Icc ((1 : ℝ) / 5) (1 / 2)) := by
  have hc : ContinuousOn (fun x : ℝ => Beta) (Set.Icc ((1 : ℝ) / 5) (1 / 2)) := continuousOn_const
  have h := ContinuousOn.mul hc continuousOn_LambdaSharpBetaCoeffSum
  exact h.congr (fun x _ => LambdaSharpSum_eq_Beta_mul_coeffSum x)

noncomputable def route2SecondDerivDenom (s t : ℝ) : ℝ := 6552 * s ^ 15 * t ^ 15

theorem route2SecondDerivDenom_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (0 : ℝ) < route2SecondDerivDenom s t := by
  unfold route2SecondDerivDenom
  positivity

/-- SymPy numerator for `deriv^[2] LambdaSharpBetaCoeff` at `a = s^6`, `(1-a) = t^6`. -/
noncomputable def route2SecondDerivNumer (s t : ℝ) : ℝ :=
  1458 * s ^ 12 + 84 * s ^ 6 * t ^ 15 + 324 * s ^ 6 * t ^ 6 - 640 * t ^ 15 - 270 * t ^ 12

/-- Closed form for `deriv^[2] LambdaSharpBetaCoeff a` on `(0,1)`. -/
noncomputable def route2SecondDerivBetaCoeffAt (a : ℝ) : ℝ :=
  route2SecondDerivNumer (a ^ ((1 : ℝ) / 6)) ((1 - a) ^ ((1 : ℝ) / 6)) /
    (6552 * (a ^ ((1 : ℝ) / 6)) ^ 11 * ((1 - a) ^ ((1 : ℝ) / 6)) ^ 15)

noncomputable def route2SecondDerivAt (ε : ℝ) : ℝ :=
  route2SecondDerivPoly (ε ^ ((1 : ℝ) / 6)) ((1 - ε) ^ ((1 : ℝ) / 6)) /
    route2SecondDerivDenom (ε ^ ((1 : ℝ) / 6)) ((1 - ε) ^ ((1 : ℝ) / 6))

private theorem route2SecondDerivAt_pos {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (0 : ℝ) < route2SecondDerivAt ε := by
  unfold route2SecondDerivAt
  have hεpos : (0 : ℝ) < ε := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) hε0
  have h1εpos : (0 : ℝ) < 1 - ε := by linarith
  have hs : (0 : ℝ) < ε ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hεpos _
  have ht : (0 : ℝ) < (1 - ε) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos h1εpos _
  exact div_pos (route2SecondDerivPoly_window_pos hε0 hε1)
    (route2SecondDerivDenom_pos hs ht)

private theorem interior_Icc_fifth_half :
    interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) = Set.Ioo ((1 : ℝ) / 5) (1 / 2) := by
  ext x
  simp [interior_Icc]

private theorem mem_interior_Icc_fifth_half {ε : ℝ}
    (hε0 : (1 : ℝ) / 5 < ε) (hε1 : ε < (1 : ℝ) / 2) :
    ε ∈ interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) := by
  rw [interior_Icc_fifth_half]
  exact ⟨hε0, hε1⟩

private theorem eps_pos_of_lt_half {ε : ℝ} (hε : (1 : ℝ) / 5 < ε) (hε1 : ε < 1 / 2) :
    (0 : ℝ) < ε := lt_trans (by norm_num : (0 : ℝ) < 1 / 5) hε

private theorem one_sub_pos_of_lt_half {ε : ℝ} (hε1 : ε < (1 : ℝ) / 2) :
    (0 : ℝ) < 1 - ε := by linarith

private theorem eps_pos_of_mem_interior {ε : ℝ}
    (hε : ε ∈ interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) :
    (0 : ℝ) < ε := by
  rw [interior_Icc_fifth_half] at hε
  exact eps_pos_of_lt_half hε.1 hε.2

private theorem one_sub_pos_of_mem_interior {ε : ℝ}
    (hε : ε ∈ interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) :
    (0 : ℝ) < 1 - ε := by
  rw [interior_Icc_fifth_half] at hε
  exact one_sub_pos_of_lt_half hε.2

private theorem mem_Ioo_of_mem_interior {ε : ℝ}
    (hε : ε ∈ interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) :
    ε ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 2) := by
  simpa [interior_Icc_fifth_half] using hε

theorem differentiableOn_LambdaSharpBetaCoeffSum :
    DifferentiableOn ℝ LambdaSharpBetaCoeffSum
      (interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) := by
  intro ε hε
  exact (differentiableAt_LambdaSharpBetaCoeffSum (mem_Ioo_of_mem_interior hε)).differentiableWithinAt

private lemma hasDerivAt_rpow_sixth {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ ((1 : ℝ) / 6)) ((1 / 6) * x ^ (-(5 : ℝ) / 6)) x := by
  have h := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 6) (x := x) (Or.inl hx.ne')
  convert h using 1
  ring

private lemma hasDerivAt_rpow_seventh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ ((7 : ℝ) / 6)) ((7 / 6) * x ^ ((1 : ℝ) / 6)) x := by
  have h := Real.hasDerivAt_rpow_const (p := (7 : ℝ) / 6) (x := x) (Or.inl hx.ne')
  convert h using 1
  ring

private lemma hasDerivAt_rpow_thirteenth {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t ^ ((13 : ℝ) / 6)) ((13 / 6) * x ^ ((7 : ℝ) / 6)) x := by
  have h := Real.hasDerivAt_rpow_const (p := (13 : ℝ) / 6) (x := x) (Or.inl hx.ne')
  convert h using 1
  ring

private lemma rpow_sixth_pow_eq {a : ℝ} (ha : 0 < a) :
    (a ^ ((1 : ℝ) / 6)) ^ 6 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num

private lemma one_sub_rpow_half_eq_t_cube {a : ℝ} (ha1 : a < 1) {t : ℝ}
    (ht : t = (1 - a) ^ ((1 : ℝ) / 6)) :
    (1 - a) ^ ((1 : ℝ) / 2) = t ^ 3 := by
  have hle : (0 : ℝ) ≤ 1 - a := by linarith
  calc
    (1 - a) ^ ((1 : ℝ) / 2) = (1 - a) ^ (((1 : ℝ) / 6) * (3 : ℝ)) := by norm_num
    _ = ((1 - a) ^ ((1 : ℝ) / 6)) ^ (3 : ℝ) := by rw [Real.rpow_mul hle]
    _ = ((1 - a) ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) := by
      exact Real.rpow_natCast ((1 - a) ^ ((1 : ℝ) / 6)) 3
    _ = t ^ 3 := by rw [ht]

private lemma one_sub_rpow_three_halves_eq_t_nine {a : ℝ} (ha1 : a < 1) {t : ℝ}
    (ht : t = (1 - a) ^ ((1 : ℝ) / 6)) :
    (1 - a) ^ ((3 : ℝ) / 2) = t ^ 9 := by
  have hle : (0 : ℝ) ≤ 1 - a := by linarith
  calc
    (1 - a) ^ ((3 : ℝ) / 2) = (1 - a) ^ (((1 : ℝ) / 6) * (9 : ℝ)) := by norm_num
    _ = ((1 - a) ^ ((1 : ℝ) / 6)) ^ (9 : ℝ) := by rw [Real.rpow_mul hle]
    _ = ((1 - a) ^ ((1 : ℝ) / 6)) ^ (9 : ℕ) := by
      exact Real.rpow_natCast ((1 - a) ^ ((1 : ℝ) / 6)) 9
    _ = t ^ 9 := by rw [ht]

private lemma one_sub_rpow_neg_half_eq_t_neg_three {a : ℝ} (ha1 : a < 1) {t : ℝ}
    (ht : t = (1 - a) ^ ((1 : ℝ) / 6)) (ht0 : 0 < t) :
    (1 - a) ^ (-((1 : ℝ) / 2)) = t ^ (-(3 : ℝ)) := by
  have hle : (0 : ℝ) ≤ 1 - a := by linarith
  symm
  calc
    t ^ (-(3 : ℝ)) = ((1 - a) ^ ((1 : ℝ) / 6)) ^ (-(3 : ℝ)) := by rw [ht]
    _ = (1 - a) ^ (((1 : ℝ) / 6) * (-(3 : ℝ))) := by rw [Real.rpow_mul hle]
    _ = (1 - a) ^ (-((1 : ℝ) / 2)) := by norm_num

private lemma one_sub_rpow_neg_three_halves_eq_t_neg_nine {a : ℝ} (ha1 : a < 1) {t : ℝ}
    (ht : t = (1 - a) ^ ((1 : ℝ) / 6)) (ht0 : 0 < t) :
    (1 - a) ^ (-((3 : ℝ) / 2)) = t ^ (-(9 : ℝ)) := by
  have hle : (0 : ℝ) ≤ 1 - a := by linarith
  symm
  calc
    t ^ (-(9 : ℝ)) = ((1 - a) ^ ((1 : ℝ) / 6)) ^ (-(9 : ℝ)) := by rw [ht]
    _ = (1 - a) ^ (((1 : ℝ) / 6) * (-(9 : ℝ))) := by rw [Real.rpow_mul hle]
    _ = (1 - a) ^ (-((3 : ℝ) / 2)) := by norm_num

noncomputable def route2DerivMuNumer (s t : ℝ) : ℝ :=
  s ^ 6 * t ^ 9 + s ^ 6 + 4 * t ^ 9 - 4 * t ^ 6

noncomputable def route2DerivMuAt (a : ℝ) : ℝ :=
  route2DerivMuNumer (a ^ ((1 : ℝ) / 6)) ((1 - a) ^ ((1 : ℝ) / 6)) /
    (2 * (a ^ ((1 : ℝ) / 6)) ^ 18 * ((1 - a) ^ ((1 : ℝ) / 6)) ^ 9)

noncomputable def route2Deriv2MuNumer (s t : ℝ) : ℝ :=
  3 * s ^ 12 - 4 * s ^ 6 * t ^ 15 - 8 * s ^ 6 * t ^ 6 - 24 * t ^ 15 + 24 * t ^ 12

noncomputable def route2Deriv2MuAt (a : ℝ) : ℝ :=
  route2Deriv2MuNumer (a ^ ((1 : ℝ) / 6)) ((1 - a) ^ ((1 : ℝ) / 6)) /
    (4 * (a ^ ((1 : ℝ) / 6)) ^ 24 * ((1 - a) ^ ((1 : ℝ) / 6)) ^ 15)

private lemma hasDerivAt_one_sub_rpow_neg_half {a : ℝ} (ha1 : a < 1) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 2))
      ((1 / 2) * (1 - a) ^ (-((3 : ℝ) / 2))) a := by
  have h1a : 0 < 1 - a := by linarith
  have hbase := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (x := 1 - a)
      (Or.inl h1a.ne')
  have hlin := HasDerivAt.const_sub 1 (hasDerivAt_id a)
  convert hbase.comp a hlin using 1
  field_simp [show (0 : ℝ) < 1 - a from h1a]
  ring

private lemma hasDerivAt_mu_num {a : ℝ} (ha1 : a < 1) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 2) - 1 - x / 2)
      ((1 / 2) * (1 - a) ^ (-((3 : ℝ) / 2)) - 1 / 2) a := by
  exact (hasDerivAt_one_sub_rpow_neg_half ha1).sub_const 1 |>.sub
    ((hasDerivAt_id a).div_const 2)

private lemma hasDerivAt_mu {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    HasDerivAt mu (route2DerivMuAt a) a := by
  have hdiv := HasDerivAt.div (hasDerivAt_mu_num ha1) (hasDerivAt_pow 2 a) (pow_ne_zero 2 ha.ne')
  convert hdiv using 1
  dsimp only [mu, route2DerivMuAt, route2DerivMuNumer]
  set s := a ^ ((1 : ℝ) / 6) with hs
  set t := (1 - a) ^ ((1 : ℝ) / 6) with ht
  have hs0 : 0 < s := Real.rpow_pos_of_pos ha _
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have hs6 : s ^ 6 = a := by simpa [hs] using rpow_sixth_pow_eq ha
  have ht6 : t ^ 6 = 1 - a := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 - a)]; norm_num
  have hnhalf := one_sub_rpow_neg_half_eq_t_neg_three ha1 ht ht0
  have hnfivehalf := one_sub_rpow_neg_three_halves_eq_t_neg_nine ha1 ht ht0
  field_simp [hs0.ne', ht0.ne', hs6, ht6, show (2 : ℝ) ≠ 0 from by norm_num]
  norm_num
  rw [hnhalf]
  rw [hnfivehalf]
  have hs18 : s ^ 18 = (s ^ 6) ^ 3 := by ring_nf
  have htneg3 : t ^ (-(3 : ℝ)) = (t ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    congr 1
    exact Real.rpow_natCast t 3
  have htneg9 : t ^ (-(9 : ℝ)) = (t ^ 9)⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    congr 1
    exact Real.rpow_natCast t 9
  have ht9 : t ^ 9 = (1 - a) * t ^ 3 := by rw [show t ^ 9 = t ^ 6 * t ^ 3 by ring_nf, ht6]
  rw [hs18, hs6, htneg3, htneg9]
  field_simp [hs0.ne', ht0.ne']
  rw [ht9]
  ring

private lemma hasDerivAt_LambdaSharpBetaCoeff' {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    HasDerivAt LambdaSharpBetaCoeff
      ((1 / 6) * a ^ (-(5 : ℝ) / 6) + (3 / 14) * (7 / 6) * a ^ ((1 : ℝ) / 6) +
        (27 / 91) * (deriv mu a * a ^ ((13 : ℝ) / 6) + mu a * (13 / 6) * a ^ ((7 : ℝ) / 6))) a := by
  have hμ := hasDerivAt_mu ha ha1
  unfold LambdaSharpBetaCoeff
  have h1 : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 6)) ((1 / 6) * a ^ (-(5 : ℝ) / 6)) a :=
    hasDerivAt_rpow_sixth ha
  have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * x ^ ((7 : ℝ) / 6) * (3 / 7))
      ((3 / 14) * (7 / 6) * a ^ ((1 : ℝ) / 6)) a := by
    have hfeq : (fun x : ℝ => (1 / 2) * x ^ ((7 : ℝ) / 6) * (3 / 7)) =
        (fun x : ℝ => (3 / 14) * x ^ ((7 : ℝ) / 6)) := by funext x; ring
    rw [hfeq]
    simpa [mul_assoc] using (hasDerivAt_rpow_seventh ha).const_mul (3 / 14)
  have h3 : HasDerivAt (fun x : ℝ => mu x * x ^ ((13 : ℝ) / 6) * (27 / 91))
      ((27 / 91) * (deriv mu a * a ^ ((13 : ℝ) / 6) + mu a * (13 / 6) * a ^ ((7 : ℝ) / 6))) a := by
    have hfeq3 : (fun x : ℝ => mu x * x ^ ((13 : ℝ) / 6) * (27 / 91)) =
        (fun x : ℝ => (27 / 91) * (mu x * x ^ ((13 : ℝ) / 6))) := by funext x; ring
    rw [hfeq3]
    convert ((hμ.mul (hasDerivAt_rpow_thirteenth ha)).const_mul (27 / 91)) using 1
    rw [← hμ.deriv]
    ring
  convert (HasDerivAt.add (HasDerivAt.add h1 h2) h3) using 1

private lemma hasDerivAt_one_sub_rpow_sixth {a : ℝ} (ha1 : a < 1) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ ((1 : ℝ) / 6))
      (-(1 / 6) * (1 - a) ^ (-(5 : ℝ) / 6)) a := by
  have h1a : 0 < 1 - a := by linarith
  have hbase := Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 6) (x := 1 - a)
      (Or.inl h1a.ne')
  have hlin := HasDerivAt.const_sub 1 (hasDerivAt_id a)
  convert hbase.comp a hlin using 1
  field_simp [show (0 : ℝ) < 1 - a from h1a]
  ring

private lemma rpow_sixth_neg_five {a : ℝ} (ha : 0 < a) (s : ℝ) (hs0 : 0 ≤ s) (hs6 : s ^ 6 = a) :
    a ^ (-(5 : ℝ) / 6) = s ^ (-5 : ℝ) := by
  rw [← hs6]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hs0]
  norm_num

private lemma rpow_neg_five_div {x : ℝ} (hx : 0 < x) :
    x ^ (-5 : ℝ) = (x ^ 5)⁻¹ := by
  rw [Real.rpow_neg hx.le 5]
  congr 1
  exact Real.rpow_natCast x 5

private lemma hasDerivAt_deriv_mu {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    HasDerivAt (deriv mu) (route2Deriv2MuAt a) a := by
  have hlocal : deriv mu =ᶠ[nhds a] (fun x => route2DerivMuAt x) := by
    have hopen : Set.Ioo (0 : ℝ) 1 ∈ nhds a := by
      exact IsOpen.mem_nhds isOpen_Ioo ⟨ha, ha1⟩
    filter_upwards [hopen] with x hx
    exact (hasDerivAt_mu hx.1 hx.2).deriv
  have hD : HasDerivAt (fun x => route2DerivMuAt x) (route2Deriv2MuAt a) a := by
    unfold route2DerivMuAt route2Deriv2MuAt route2DerivMuNumer route2Deriv2MuNumer
    set s := a ^ ((1 : ℝ) / 6) with hs
    set t := (1 - a) ^ ((1 : ℝ) / 6) with ht
    have hs0 : 0 < s := Real.rpow_pos_of_pos ha _
    have ht0 : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    have hs6 : s ^ 6 = a := by simpa [hs] using rpow_sixth_pow_eq ha
    have ht6 : t ^ 6 = 1 - a := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 - a)]; norm_num
    have hsneg : a ^ (-(5 : ℝ) / 6) = s ^ (-5 : ℝ) := rpow_sixth_neg_five ha s hs0.le hs6
    have htneg : (1 - a) ^ (-(5 : ℝ) / 6) = t ^ (-5 : ℝ) := by
      rw [← ht6]
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul ht0.le]
      norm_num
    have hs_neg_div := rpow_neg_five_div hs0
    have ht_neg_div := rpow_neg_five_div ht0
    have hs_deriv : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 6)) ((1 / 6) / s ^ 5) a := by
      convert hasDerivAt_rpow_sixth ha using 1
      rw [hsneg, hs_neg_div]
      ring
    have ht_deriv : HasDerivAt (fun x : ℝ => (1 - x) ^ ((1 : ℝ) / 6)) (-(1 / 6) / t ^ 5) a := by
      convert hasDerivAt_one_sub_rpow_sixth ha1 using 1
      rw [htneg, ht_neg_div]
      ring
    have hs6d : HasDerivAt (fun x : ℝ => (x ^ ((1 : ℝ) / 6)) ^ 6)
        (6 * s ^ 5 * ((1 / 6) / s ^ 5)) a := by
      convert hs_deriv.pow 6 using 1 <;> ring
    have ht9d : HasDerivAt (fun x : ℝ => ((1 - x) ^ ((1 : ℝ) / 6)) ^ 9)
        (9 * t ^ 8 * (-(1 / 6) / t ^ 5)) a := by
      convert ht_deriv.pow 9 using 1 <;> ring
    have ht6d : HasDerivAt (fun x : ℝ => ((1 - x) ^ ((1 : ℝ) / 6)) ^ 6)
        (6 * t ^ 5 * (-(1 / 6) / t ^ 5)) a := by
      convert ht_deriv.pow 6 using 1 <;> ring
    have hs18d : HasDerivAt (fun x : ℝ => (x ^ ((1 : ℝ) / 6)) ^ 18)
        (18 * s ^ 17 * ((1 / 6) / s ^ 5)) a := by
      convert hs_deriv.pow 18 using 1 <;> ring
    have hs6t9d : HasDerivAt (fun x : ℝ => ((x ^ ((1 : ℝ) / 6)) ^ 6) * ((1 - x) ^ ((1 : ℝ) / 6)) ^ 9)
        (6 * s ^ 5 * ((1 / 6) / s ^ 5) * t ^ 9 + s ^ 6 * (9 * t ^ 8 * (-(1 / 6) / t ^ 5))) a := by
      exact hs6d.mul ht9d
    have h4t9 : HasDerivAt (fun x : ℝ => 4 * ((1 - x) ^ ((1 : ℝ) / 6)) ^ 9)
        (4 * (9 * t ^ 8 * (-(1 / 6) / t ^ 5))) a := by
      convert ht9d.const_mul 4 using 1 <;> ring
    have hN : HasDerivAt
        (fun x : ℝ => ((x ^ ((1 : ℝ) / 6)) ^ 6) * ((1 - x) ^ ((1 : ℝ) / 6)) ^ 9 +
          (x ^ ((1 : ℝ) / 6)) ^ 6 + 4 * ((1 - x) ^ ((1 : ℝ) / 6)) ^ 9 - 4 * ((1 - x) ^ ((1 : ℝ) / 6)) ^ 6)
        ((6 * s ^ 5 * ((1 / 6) / s ^ 5) * t ^ 9 + s ^ 6 * (9 * t ^ 8 * (-(1 / 6) / t ^ 5))) +
          6 * s ^ 5 * ((1 / 6) / s ^ 5) + 4 * (9 * t ^ 8 * (-(1 / 6) / t ^ 5)) -
          4 * (6 * t ^ 5 * (-(1 / 6) / t ^ 5))) a := by
      exact ((hs6t9d.add hs6d).add h4t9).sub (ht6d.const_mul 4)
    have hDen : HasDerivAt (fun x : ℝ => 2 * (x ^ ((1 : ℝ) / 6)) ^ 18 * ((1 - x) ^ ((1 : ℝ) / 6)) ^ 9)
        (2 * (18 * s ^ 17 * ((1 / 6) / s ^ 5) * t ^ 9 + s ^ 18 * (9 * t ^ 8 * (-(1 / 6) / t ^ 5)))) a := by
        convert ((hs18d.const_mul 2).mul ht9d) using 1 <;> ring
    have hDenval : (2 * (a ^ ((1 : ℝ) / 6)) ^ 18 * ((1 - a) ^ ((1 : ℝ) / 6)) ^ 9) ≠ 0 := by
      rw [← hs, ← ht]
      positivity
    have hF := HasDerivAt.div hN hDen hDenval
    convert hF using 1
    field_simp [hs0.ne', ht0.ne', show (2 : ℝ) ≠ 0 from by norm_num,
      show (4 : ℝ) ≠ 0 from by norm_num]
    ring
  exact hD.congr_of_eventuallyEq hlocal

private lemma hasDerivAt_deriv_rpow_thirteenth {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (13 / 6) * t ^ ((7 : ℝ) / 6))
      ((13 / 6) * (7 / 6) * x ^ ((1 : ℝ) / 6)) x := by
  convert (hasDerivAt_rpow_seventh hx).const_mul (13 / 6) using 1 <;> ring

private lemma hasDerivAt_deriv2_rpow_sixth {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (1 / 6) * t ^ (-(5 : ℝ) / 6))
      ((1 / 6) * (-(5 / 6)) * x ^ (-(11 : ℝ) / 6)) x := by
  have h := Real.hasDerivAt_rpow_const (p := (-(5 : ℝ) / 6)) (x := x) (Or.inl hx.ne')
  have hneg : HasDerivAt (fun t => t ^ (-(5 : ℝ) / 6))
      (-(5 / 6) * x ^ (-(11 : ℝ) / 6)) x := by
    convert h using 1 <;> ring
  convert hneg.const_mul (1 / 6) using 1 <;> ring

private lemma hasDerivAt_deriv2_rpow_seventh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (7 / 6) * t ^ ((1 : ℝ) / 6))
      ((7 / 6) * (1 / 6) * x ^ (-(5 : ℝ) / 6)) x := by
  convert (hasDerivAt_rpow_sixth hx).const_mul (7 / 6) using 1 <;> ring

private lemma rpow_sixth_pos_real (s : ℝ) (hs0 : 0 ≤ s) (n : ℕ) :
    (s ^ (6 : ℕ)) ^ ((n : ℝ) / 6) = s ^ (n : ℝ) := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hs0]
  congr 1
  ring

private lemma rpow_sixth_pos (s : ℝ) (hs0 : 0 ≤ s) (n : ℕ) :
    (s ^ (6 : ℕ)) ^ ((n : ℝ) / 6) = s ^ n := by
  rw [rpow_sixth_pos_real s hs0 n]
  rw [Real.rpow_natCast]

private lemma rpow_sixth_neg_inv (s : ℝ) (hs0 : 0 ≤ s) (n : ℕ) :
    (s ^ (6 : ℕ)) ^ (-(n : ℝ) / 6) = (s ^ n)⁻¹ := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hs0]
  conv_lhs => arg 2; ring_nf
  rw [Real.rpow_neg hs0 (n : ℝ)]
  congr 1
  exact Real.rpow_natCast s n

private lemma rpow_neg_div_inv {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx (n : ℝ)]
  congr 1
  exact Real.rpow_natCast x n

private lemma rpow_sixth_one (s : ℝ) (hs0 : 0 ≤ s) :
    (s ^ 6) ^ ((1 : ℝ) / 6) = s := by
  rw [show (s ^ 6) = (s ^ (6 : ℕ)) by rfl]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hs0]
  norm_num

private lemma hasDerivAt_deriv_LambdaSharpBetaCoeff {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    HasDerivAt (deriv LambdaSharpBetaCoeff) (route2SecondDerivBetaCoeffAt a) a := by
  let F : ℝ → ℝ := fun x =>
    1 / 6 * x ^ (-(5 : ℝ) / 6) + 3 / 14 * (7 / 6 * x ^ ((1 : ℝ) / 6)) +
      27 / 91 * (deriv mu x * x ^ ((13 : ℝ) / 6) + mu x * (13 / 6 * x ^ ((7 : ℝ) / 6)))
  have hlocal : deriv LambdaSharpBetaCoeff =ᶠ[nhds a] F := by
    have hopen : Set.Ioo (0 : ℝ) 1 ∈ nhds a := by
      exact IsOpen.mem_nhds isOpen_Ioo ⟨ha, ha1⟩
    filter_upwards [hopen] with x hx
    have hxderiv : deriv LambdaSharpBetaCoeff x =
        ((1 / 6) * x ^ (-(5 : ℝ) / 6) + (3 / 14) * (7 / 6) * x ^ ((1 : ℝ) / 6) +
          (27 / 91) * (deriv mu x * x ^ ((13 : ℝ) / 6) + mu x * (13 / 6) * x ^ ((7 : ℝ) / 6))) :=
      (hasDerivAt_LambdaSharpBetaCoeff' hx.1 hx.2).deriv
    exact hxderiv.trans (by dsimp [F]; ring_nf)
  have hD : HasDerivAt F (route2SecondDerivBetaCoeffAt a) a := by
    have hA := hasDerivAt_deriv2_rpow_sixth ha
    have hB := hasDerivAt_deriv2_rpow_seventh ha
    have hμ' := hasDerivAt_deriv_mu ha ha1
    have hμ := hasDerivAt_mu ha ha1
    have h7 := hasDerivAt_rpow_seventh ha
    have hterm := ((hμ'.mul (hasDerivAt_rpow_thirteenth ha)).add
      (hμ.mul (h7.const_mul (13 / 6)))).const_mul (27 / 91)
    have hsum : HasDerivAt F (route2SecondDerivBetaCoeffAt a) a := by
      convert (HasDerivAt.add (HasDerivAt.add hA (hB.const_mul (3 / 14))) hterm) using 1
      · unfold route2SecondDerivBetaCoeffAt route2SecondDerivNumer
        set s := a ^ ((1 : ℝ) / 6) with hs
        set t := (1 - a) ^ ((1 : ℝ) / 6) with ht
        have hs0 : 0 < s := Real.rpow_pos_of_pos ha _
        have ht0 : 0 < t := Real.rpow_pos_of_pos (by linarith) _
        have hs6 : s ^ 6 = a := by simpa [hs] using rpow_sixth_pow_eq ha
        rw [hμ.deriv]
        unfold mu route2DerivMuAt route2Deriv2MuAt route2DerivMuNumer route2Deriv2MuNumer
        rw [← hs6]
        norm_num
        rw [show (1 - s ^ 6) = (1 - a) by rw [← hs6]]
        rw [show (1 - a) ^ ((1 : ℝ) / 6) = t by exact ht.symm]
        rw [rpow_sixth_one s hs0.le]
        rw [show (s ^ (6 : ℕ)) ^ (-((11 : ℝ) / 6)) = (s ^ (6 : ℕ)) ^ (-(11 : ℝ) / 6) by norm_num]
        rw [show (s ^ (6 : ℕ)) ^ (-((5 : ℝ) / 6)) = (s ^ (6 : ℕ)) ^ (-(5 : ℝ) / 6) by norm_num]
        rw [show (s ^ (6 : ℕ)) ^ (-(11 : ℝ) / 6) = (s ^ 11)⁻¹ by exact rpow_sixth_neg_inv s hs0.le 11]
        rw [show (s ^ (6 : ℕ)) ^ (-(5 : ℝ) / 6) = (s ^ 5)⁻¹ by exact rpow_sixth_neg_inv s hs0.le 5]
        rw [show (s ^ (6 : ℕ)) ^ ((13 : ℝ) / 6) = s ^ 13 by exact rpow_sixth_pos s hs0.le 13]
        rw [show (s ^ (6 : ℕ)) ^ ((7 : ℝ) / 6) = s ^ 7 by exact rpow_sixth_pos s hs0.le 7]
        rw [show (1 - a) ^ (-((1 : ℝ) / 2)) = t ^ (-(3 : ℝ)) by
          exact one_sub_rpow_neg_half_eq_t_neg_three ha1 ht ht0]
        rw [show t ^ (-(3 : ℝ)) = (t ^ 3)⁻¹ by exact rpow_neg_div_inv ht0.le 3]
        field_simp [hs0.ne', ht0.ne', show (6552 : ℝ) ≠ 0 from by norm_num]
        ring
    exact hsum
  exact hD.congr_of_eventuallyEq hlocal

private theorem route2SecondDerivPoly_eq_combined {s t : ℝ} (hst : s ^ 6 + t ^ 6 = 1) :
    route2SecondDerivPoly s t =
      route2SecondDerivNumer s t * s ^ 4 + route2SecondDerivNumer t s * t ^ 4 := by
  have h :
      route2SecondDerivPoly s t -
          (route2SecondDerivNumer s t * s ^ 4 + route2SecondDerivNumer t s * t ^ 4) =
        -135 * s ^ 15 * t ^ 4 * (s ^ 6 + t ^ 6 - 1) := by
    unfold route2SecondDerivPoly route2SecondDerivNumer
    ring
  have hzero : -135 * s ^ 15 * t ^ 4 * (s ^ 6 + t ^ 6 - 1) = 0 := by rw [hst]; ring
  linarith [h, hzero]

/-- SymPy identity: `deriv^[2] LambdaSharpBetaCoeff a = route2SecondDerivBetaCoeffAt a`. -/
private theorem deriv2_LambdaSharpBetaCoeff_eq_route2Term {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    deriv (deriv LambdaSharpBetaCoeff) a = route2SecondDerivBetaCoeffAt a :=
  (hasDerivAt_deriv_LambdaSharpBetaCoeff ha ha1).deriv

private theorem route2SecondDerivAt_eq_sum {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    route2SecondDerivAt ε =
      route2SecondDerivBetaCoeffAt ε + route2SecondDerivBetaCoeffAt (1 - ε) := by
  unfold route2SecondDerivAt route2SecondDerivBetaCoeffAt route2SecondDerivNumer route2SecondDerivDenom
  set s := ε ^ ((1 : ℝ) / 6) with hs_def
  set t := (1 - ε) ^ ((1 : ℝ) / 6) with ht_def
  have hs : 0 < s := Real.rpow_pos_of_pos hε _
  have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have hst : s ^ 6 + t ^ 6 = 1 := by
    rw [hs_def, ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hε.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 - ε)]
    norm_num
  rw [hs_def, ht_def, route2SecondDerivPoly_eq_combined hst]
  unfold route2SecondDerivNumer
  field_simp [hs.ne', ht.ne', show (6552 : ℝ) ≠ 0 from by norm_num]
  ring

private lemma differentiableAt_deriv_LambdaSharpBetaCoeff {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    DifferentiableAt ℝ (deriv LambdaSharpBetaCoeff) a :=
  (hasDerivAt_deriv_LambdaSharpBetaCoeff ha ha1).differentiableAt

theorem differentiableOn_deriv_LambdaSharpBetaCoeffSum :
    DifferentiableOn ℝ (deriv LambdaSharpBetaCoeffSum)
      (interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) := by
  intro ε hε
  have hIoo := mem_Ioo_of_mem_interior hε
  have hεpos := eps_pos_of_lt_half hIoo.1 hIoo.2
  have h1εpos := one_sub_pos_of_lt_half hIoo.2
  have h1ε1 : 1 - ε < 1 := by linarith
  have hleft := differentiableAt_deriv_LambdaSharpBetaCoeff hεpos (by linarith)
  have hright : DifferentiableAt ℝ (deriv (LambdaSharpBetaCoeff ∘ fun t : ℝ => 1 - t)) ε := by
    have h_open : interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) ∈ nhds ε :=
      IsOpen.mem_nhds isOpen_interior hε
    have hcomp : DifferentiableAt ℝ (fun x : ℝ => deriv LambdaSharpBetaCoeff (1 - x)) ε :=
      (differentiableAt_deriv_LambdaSharpBetaCoeff h1εpos (by linarith)).comp ε
        (DifferentiableAt.const_sub differentiableAt_id 1)
    have h_eq : deriv (LambdaSharpBetaCoeff ∘ fun x : ℝ => 1 - x) =ᶠ[nhds ε]
        (fun x : ℝ => -deriv LambdaSharpBetaCoeff (1 - x)) := by
      filter_upwards [h_open] with y hy
      have hIoo := mem_Ioo_of_mem_interior hy
      have hypos := eps_pos_of_lt_half hIoo.1 hIoo.2
      have h1ypos := one_sub_pos_of_lt_half hIoo.2
      have h1y1 : 1 - y < 1 := by linarith
      calc
        deriv (LambdaSharpBetaCoeff ∘ fun x => 1 - x) y
            = deriv LambdaSharpBetaCoeff (1 - y) * deriv (fun x : ℝ => 1 - x) y :=
          deriv_comp (x := y) (differentiableAt_LambdaSharpBetaCoeff h1ypos h1y1)
            (DifferentiableAt.const_sub differentiableAt_id 1)
        _ = -deriv LambdaSharpBetaCoeff (1 - y) := by
          have hsub2 : deriv (fun x : ℝ => 1 - x) y = (-1 : ℝ) := by
            have h := deriv_const_sub (1 : ℝ) (f := id) (x := y)
            simpa using h
          rw [hsub2]
          ring
    have h' : DifferentiableAt ℝ (fun x : ℝ => -deriv LambdaSharpBetaCoeff (1 - x)) ε :=
      hcomp.neg
    exact h_eq.symm.differentiableAt_iff.mp h'
  have hEq_fun : deriv LambdaSharpBetaCoeffSum =ᶠ[nhds ε] fun y : ℝ =>
      deriv LambdaSharpBetaCoeff y + deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t) y := by
    have h_open : interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) ∈ nhds ε :=
      IsOpen.mem_nhds isOpen_interior hε
    filter_upwards [h_open] with y hy
    have hIoo := mem_Ioo_of_mem_interior hy
    have hypos := eps_pos_of_lt_half hIoo.1 hIoo.2
    have h1ypos := one_sub_pos_of_lt_half hIoo.2
    have h1y1 : 1 - y < 1 := by linarith
    unfold LambdaSharpBetaCoeffSum
    rw [deriv_add]
    · rfl
    · exact differentiableAt_LambdaSharpBetaCoeff hypos (by linarith)
    · exact (differentiableAt_LambdaSharpBetaCoeff h1ypos h1y1).comp y
        (DifferentiableAt.const_sub differentiableAt_id 1)
  exact ((hEq_fun.differentiableAt_iff (𝕜 := ℝ)).mpr (DifferentiableAt.add hleft hright)).differentiableWithinAt

private theorem deriv2_LambdaSharpBetaCoeffSum_eq_add {ε : ℝ}
    (hε : ε ∈ interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) :
    deriv (deriv LambdaSharpBetaCoeffSum) ε =
      deriv (deriv LambdaSharpBetaCoeff) ε + deriv (deriv LambdaSharpBetaCoeff) (1 - ε) := by
  have hIoo := mem_Ioo_of_mem_interior hε
  have hεpos := eps_pos_of_lt_half hIoo.1 hIoo.2
  have h1εpos := one_sub_pos_of_lt_half hIoo.2
  have hfd : DifferentiableAt ℝ (deriv LambdaSharpBetaCoeff) ε :=
    differentiableAt_deriv_LambdaSharpBetaCoeff hεpos (by linarith)
  have hhd : DifferentiableAt ℝ (deriv (LambdaSharpBetaCoeff ∘ fun x => 1 - x)) ε := by
    have h_open : interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) ∈ nhds ε :=
      IsOpen.mem_nhds isOpen_interior hε
    have h : DifferentiableAt ℝ (fun x : ℝ => deriv LambdaSharpBetaCoeff (1 - x)) ε :=
      (differentiableAt_deriv_LambdaSharpBetaCoeff h1εpos (by linarith)).comp ε
        (DifferentiableAt.const_sub differentiableAt_id 1)
    have h_eq : deriv (LambdaSharpBetaCoeff ∘ fun x => 1 - x) =ᶠ[nhds ε]
        (fun x : ℝ => -deriv LambdaSharpBetaCoeff (1 - x)) := by
      filter_upwards [h_open] with y hy
      have hIoo := mem_Ioo_of_mem_interior hy
      have hypos := eps_pos_of_lt_half hIoo.1 hIoo.2
      have h1ypos := one_sub_pos_of_lt_half hIoo.2
      have h1y1 : 1 - y < 1 := by linarith
      calc
        deriv (LambdaSharpBetaCoeff ∘ fun x => 1 - x) y
            = deriv LambdaSharpBetaCoeff (1 - y) * deriv (fun x : ℝ => 1 - x) y :=
          deriv_comp (x := y) (differentiableAt_LambdaSharpBetaCoeff h1ypos h1y1)
            (DifferentiableAt.const_sub differentiableAt_id 1)
        _ = deriv LambdaSharpBetaCoeff (1 - y) * (-1 : ℝ) := by
          have hsub2 : deriv (fun x : ℝ => 1 - x) y = (-1 : ℝ) := by
            have h := deriv_const_sub (1 : ℝ) (f := id) (x := y)
            simpa using h
          rw [hsub2]
        _ = -deriv LambdaSharpBetaCoeff (1 - y) := by ring
    have h' : DifferentiableAt ℝ (fun x : ℝ => -deriv LambdaSharpBetaCoeff (1 - x)) ε :=
      h.neg
    exact (h_eq.symm.differentiableAt_iff.mp h')
  have hφ' : deriv (deriv (LambdaSharpBetaCoeff ∘ fun x => 1 - x)) ε = deriv (deriv LambdaSharpBetaCoeff) (1 - ε) := by
    have h1ε1 : 1 - ε < 1 := by linarith
    have h_deriv_sub2 : deriv (fun x : ℝ => 1 - x) ε = (-1 : ℝ) := by
      have h := deriv_const_sub (1 : ℝ) (f := id) (x := ε)
      simpa using h
    have h_deriv_comp : deriv (fun x : ℝ => deriv LambdaSharpBetaCoeff (1 - x)) ε =
        deriv (deriv LambdaSharpBetaCoeff) (1 - ε) * deriv (fun x : ℝ => 1 - x) ε :=
      calc
        deriv (fun x : ℝ => deriv LambdaSharpBetaCoeff (1 - x)) ε
            = deriv ((deriv LambdaSharpBetaCoeff) ∘ (fun x : ℝ => 1 - x)) ε := rfl
        _ = deriv (deriv LambdaSharpBetaCoeff) ((fun x : ℝ => 1 - x) ε) * deriv (fun x : ℝ => 1 - x) ε :=
          deriv_comp (x := ε) (differentiableAt_deriv_LambdaSharpBetaCoeff h1εpos h1ε1)
            (DifferentiableAt.const_sub differentiableAt_id 1)
        _ = deriv (deriv LambdaSharpBetaCoeff) (1 - ε) * deriv (fun x : ℝ => 1 - x) ε := rfl
    calc
      deriv (deriv (LambdaSharpBetaCoeff ∘ fun x => 1 - x)) ε
          = deriv (fun x : ℝ => -deriv LambdaSharpBetaCoeff (1 - x)) ε := by
        refine (Filter.EventuallyEq.deriv_eq ?_).symm
        have h_open : interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) ∈ nhds ε :=
          IsOpen.mem_nhds isOpen_interior hε
        filter_upwards [h_open] with y hy
        have hIoo := mem_Ioo_of_mem_interior hy
        have hypos := eps_pos_of_lt_half hIoo.1 hIoo.2
        have h1ypos := one_sub_pos_of_lt_half hIoo.2
        have h1y1 : 1 - y < 1 := by linarith
        have h_temp : deriv (LambdaSharpBetaCoeff ∘ (fun t => 1 - t)) y =
            -deriv LambdaSharpBetaCoeff (1 - y) := by
          calc
            deriv (LambdaSharpBetaCoeff ∘ (fun t : ℝ => 1 - t)) y
                = deriv LambdaSharpBetaCoeff ((1 - y)) * deriv (fun t : ℝ => 1 - t) y :=
              deriv_comp (x := y) (differentiableAt_LambdaSharpBetaCoeff h1ypos h1y1)
                (DifferentiableAt.const_sub differentiableAt_id 1)
            _ = deriv LambdaSharpBetaCoeff (1 - y) * (-1 : ℝ) := by
              have h_sub2 : deriv (fun t : ℝ => 1 - t) y = (-1 : ℝ) := by
                have h := deriv_const_sub (1 : ℝ) (f := id) (x := y)
                simpa using h
              rw [h_sub2]
            _ = -deriv LambdaSharpBetaCoeff (1 - y) := by ring
        simpa [h_temp]
      _ = -deriv (fun x : ℝ => deriv LambdaSharpBetaCoeff (1 - x)) ε := by simpa using deriv_neg (f := fun x : ℝ => deriv LambdaSharpBetaCoeff (1 - x)) (x := ε)
      _ = -(deriv (deriv LambdaSharpBetaCoeff) (1 - ε) * deriv (fun x : ℝ => 1 - x) ε) := by
        rw [h_deriv_comp]
      _ = -(deriv (deriv LambdaSharpBetaCoeff) (1 - ε) * (-1 : ℝ)) := by rw [h_deriv_sub2]
      _ = deriv (deriv LambdaSharpBetaCoeff) (1 - ε) := by ring
  rw [show deriv (deriv LambdaSharpBetaCoeffSum) ε =
      deriv (deriv (fun x => LambdaSharpBetaCoeff x + LambdaSharpBetaCoeff (1 - x))) ε from by
    unfold LambdaSharpBetaCoeffSum; rfl]
  have hsplit :
      deriv (deriv (fun x => LambdaSharpBetaCoeff x + LambdaSharpBetaCoeff (1 - x))) ε =
        deriv (deriv LambdaSharpBetaCoeff) ε +
          deriv (deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t)) ε := by
    have h_open : interior (Set.Icc ((1 : ℝ) / 5) (1 / 2)) ∈ nhds ε :=
      IsOpen.mem_nhds isOpen_interior hε
    have h_eq_nhds : Filter.EventuallyEq (nhds ε)
        (deriv (fun x : ℝ => LambdaSharpBetaCoeff x + LambdaSharpBetaCoeff (1 - x)))
        (deriv LambdaSharpBetaCoeff + deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t)) := by
      filter_upwards [h_open] with x hx
      have hIoo := mem_Ioo_of_mem_interior hx
      have hxpos := eps_pos_of_lt_half hIoo.1 hIoo.2
      have h1xpos := one_sub_pos_of_lt_half hIoo.2
      have h1x1 : 1 - x < 1 := by linarith
      calc
        deriv (fun y : ℝ => LambdaSharpBetaCoeff y + LambdaSharpBetaCoeff (1 - y)) x
            = deriv (LambdaSharpBetaCoeff + (LambdaSharpBetaCoeff ∘ fun t => 1 - t)) x := rfl
        _ = deriv LambdaSharpBetaCoeff x + deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t) x :=
          deriv_add (differentiableAt_LambdaSharpBetaCoeff hxpos (by linarith))
            ((differentiableAt_LambdaSharpBetaCoeff h1xpos h1x1).comp x
              (DifferentiableAt.const_sub differentiableAt_id 1))
        _ = (deriv LambdaSharpBetaCoeff + deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t)) x := rfl
    calc
      deriv (deriv (fun x => LambdaSharpBetaCoeff x + LambdaSharpBetaCoeff (1 - x))) ε
          = deriv (deriv LambdaSharpBetaCoeff + deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t)) ε :=
        h_eq_nhds.deriv_eq
      _ = deriv (deriv LambdaSharpBetaCoeff) ε + deriv (deriv (LambdaSharpBetaCoeff ∘ fun t => 1 - t)) ε :=
        deriv_add hfd hhd
  rw [hsplit, hφ']

theorem deriv2_LambdaSharpBetaCoeffSum_eq_route2 {ε : ℝ}
    (hε : ε ∈ interior (Set.Icc ((1 : ℝ) / 5) (1 / 2))) :
    deriv (deriv LambdaSharpBetaCoeffSum) ε = route2SecondDerivAt ε := by
  rw [deriv2_LambdaSharpBetaCoeffSum_eq_add hε]
  have hIoo := mem_Ioo_of_mem_interior hε
  have hεpos := eps_pos_of_lt_half hIoo.1 hIoo.2
  have h1εpos := one_sub_pos_of_lt_half hIoo.2
  rw [route2SecondDerivAt_eq_sum hεpos (by linarith [hIoo.1, hIoo.2])]
  congr 1
  · exact deriv2_LambdaSharpBetaCoeff_eq_route2Term hεpos (by linarith [hIoo.1, hIoo.2])
  · exact deriv2_LambdaSharpBetaCoeff_eq_route2Term h1εpos (by linarith [hIoo.1])

theorem LambdaSharpBetaCoeffSum_convexOn :
    ConvexOn ℝ (Set.Icc ((1 : ℝ) / 5) (1 / 2)) LambdaSharpBetaCoeffSum := by
  refine convexOn_of_deriv2_nonneg (convex_Icc _ _) continuousOn_LambdaSharpBetaCoeffSum
    differentiableOn_LambdaSharpBetaCoeffSum differentiableOn_deriv_LambdaSharpBetaCoeffSum ?_
  intro ε hε
  have hε0 : (1 : ℝ) / 5 ≤ ε := (interior_subset (s := Set.Icc ((1 : ℝ) / 5) (1 / 2)) hε).1
  have hε1 : ε ≤ (1 : ℝ) / 2 := (interior_subset (s := Set.Icc ((1 : ℝ) / 5) (1 / 2)) hε).2
  have hderiv2 : deriv^[2] LambdaSharpBetaCoeffSum ε = route2SecondDerivAt ε := by
    show deriv (deriv LambdaSharpBetaCoeffSum) ε = route2SecondDerivAt ε
    exact deriv2_LambdaSharpBetaCoeffSum_eq_route2 hε
  rw [hderiv2]
  exact le_of_lt (route2SecondDerivAt_pos hε0 hε1)

theorem LambdaSharpSum_convexOn :
    ConvexOn ℝ (Set.Icc ((1 : ℝ) / 5) (1 / 2)) LambdaSharpSum := by
  have h := LambdaSharpBetaCoeffSum_convexOn.smul
    (le_trans (by norm_num : (0 : ℝ) ≤ 257 / 100) Beta_ge)
  refine ⟨h.1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [LambdaSharpSum_eq_Beta_mul_coeffSum, Pi.smul_apply, smul_eq_mul]
  exact h.2 hx hy ha hb hab

theorem LambdaSharpSum_le_fifth {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    LambdaSharpSum ε ≤ LambdaSharpSum ((1 : ℝ) / 5) := by
  by_cases hε : ε = (1 : ℝ) / 2
  · rw [hε]
    exact LambdaSharpSum_half_le_fifth
  · have hconv := LambdaSharpSum_convexOn
    have ha : (0 : ℝ) ≤ (1 / 2 - ε) / (3 / 10) := by
      have : ε ≤ (1 : ℝ) / 2 := hε1
      field_simp; linarith
    have hb : (0 : ℝ) ≤ (ε - 1 / 5) / (3 / 10) := by field_simp; linarith
    have hab : (1 / 2 - ε) / (3 / 10) + (ε - 1 / 5) / (3 / 10) = 1 := by field_simp; ring
    set a := (1 / 2 - ε) / (3 / 10) with ha_def
    set b := (ε - 1 / 5) / (3 / 10) with hb_def
    have hcomb : a • ((1 : ℝ) / 5) + b • ((1 : ℝ) / 2) = ε := by
      simp only [ha_def, hb_def]
      field_simp; ring
    have hcomb' : a * ((1 : ℝ) / 5) + b * ((1 : ℝ) / 2) = ε := by
      simpa [Pi.smul_apply, smul_eq_mul] using hcomb
    have hle := hconv.le_on_segment' (by norm_num : (1 / 5 : ℝ) ∈ _)
      (by norm_num : (1 / 2 : ℝ) ∈ _) ha hb hab
    rw [max_eq_left LambdaSharpSum_half_le_fifth] at hle
    exact hcomb' ▸ hle

theorem LambdaSharpSum_le_Lammaj_uncond {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    LambdaSharpSum ε ≤ Lam1maj + Lam4maj :=
  le_trans (LambdaSharpSum_le_fifth hε0 hε1) LambdaSharpSum_fifth_le_Lammaj

end LeanEhpD3.DeltaRoute2
