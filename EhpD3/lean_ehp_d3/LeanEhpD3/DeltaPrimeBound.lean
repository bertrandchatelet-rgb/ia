import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaPrimeClose
import LeanEhpD3.DeltaPrimeAsm
import LeanEhpD3.DeltaPrimeM
import LeanEhpD3.DeltaPrimeE
import LeanEhpD3.DeltaPrimeId
import LeanEhpD3.LemmaPsi
import LeanEhpD3.V1

/-!
# Theorem Δ′ — `M(ε) ≥ B − 2 ε^{5/6}` on `(0,1/5]`
-/

namespace LeanEhpD3.DeltaPrimeBound

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound LeanEhpD3.DeltaPrime LeanEhpD3.DeltaPrimeClose
open LeanEhpD3.DeltaPrimeAsm LeanEhpD3.DeltaPrimeM LeanEhpD3.DeltaPrimeE
open LeanEhpD3.DeltaPrimeId LeanEhpD3.LemmaPsi LeanEhpD3.V1

/-! ## Rational comparisons -/

theorem two_pow_sixth_ge : (10 : ℝ) / 9 ≤ (2 : ℝ) ^ ((1 : ℝ) / 6) := by
  have hR : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpow : ((10 : ℝ) / 9) ^ (6 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

theorem two_pow_neg_sixth_le : (2 : ℝ) ^ (-((1 : ℝ) / 6)) ≤ (9 : ℝ) / 10 := by
  have hge := two_pow_sixth_ge
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos (by norm_num) _
  have : (2 : ℝ) ^ (-((1 : ℝ) / 6)) = ((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [this]
  exact ((inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 10 / 9)).mpr hge).trans (le_of_eq (by norm_num))

theorem sqrt2_le : √(2 : ℝ) ≤ (99 : ℝ) / 70 := by
  have : (2 : ℝ) ≤ ((99 : ℝ) / 70) ^ 2 := by norm_num
  have := Real.sqrt_le_sqrt this
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 99 / 70)] at this

theorem two_pow_two_thirds_ge : (25 : ℝ) / 16 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have h3 : (5 : ℝ) / 4 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hR : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpow : ((5 : ℝ) / 4) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [hR]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have hsq : ((5 : ℝ) / 4) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h3 2
  have hR : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rwa [show ((5 : ℝ) / 4) ^ (2 : ℕ) = (25 : ℝ) / 16 from by norm_num, hR] at hsq

theorem two_pow_neg_two_thirds_le : (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ (16 : ℝ) / 25 := by
  have hge := two_pow_two_thirds_ge
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have : (2 : ℝ) ^ (-((2 : ℝ) / 3)) = ((2 : ℝ) ^ ((2 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [this]
  exact ((inv_le_inv₀ hpos (by norm_num)).mpr hge).trans (le_of_eq (by norm_num))

theorem four_fifths_cbrt_ge : (9 : ℝ) / 10 ≤ ((4 : ℝ) / 5) ^ ((1 : ℝ) / 3) := by
  have hR : (((4 : ℝ) / 5) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (4 : ℝ) / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    norm_num
  have hpow : ((9 : ℝ) / 10) ^ (3 : ℕ) ≤ (((4 : ℝ) / 5) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow

theorem four_fifths_neg_cbrt_le :
    ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) ≤ (10 : ℝ) / 9 := by
  have hge := four_fifths_cbrt_ge
  have hpos : (0 : ℝ) < ((4 : ℝ) / 5) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have : ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) = (((4 : ℝ) / 5) ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  rw [this]
  exact ((inv_le_inv₀ hpos (by norm_num)).mpr hge).trans (le_of_eq (by norm_num))

theorem five_pow_sixth_ge : (13 : ℝ) / 10 ≤ (5 : ℝ) ^ ((1 : ℝ) / 6) := by
  have h3 : (17 : ℝ) / 10 ≤ (5 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hR : ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    have hpow : ((17 : ℝ) / 10) ^ (3 : ℕ) ≤ ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [hR]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have hsq : ((13 : ℝ) / 10) ^ (2 : ℕ) ≤ (17 : ℝ) / 10 := by norm_num
  have hsqrt := Real.sqrt_le_sqrt (le_trans hsq h3)
  have hL : √(((13 : ℝ) / 10) ^ (2 : ℕ)) = (13 : ℝ) / 10 :=
    Real.sqrt_sq (by norm_num)
  have hR : √((5 : ℝ) ^ ((1 : ℝ) / 3)) = (5 : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  rwa [hL, hR] at hsqrt

theorem fifth_pow_sixth_le : ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) ≤ (10 : ℝ) / 13 := by
  have hge := five_pow_sixth_ge
  have hpos : (0 : ℝ) < (5 : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : ((1 : ℝ) / 5) ^ ((1 : ℝ) / 6) = ((5 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
    rw [show (1 : ℝ) / 5 = (5 : ℝ)⁻¹ from one_div _,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 5)]
  rw [hinv]
  exact ((inv_le_inv₀ hpos (by norm_num)).mpr hge).trans (le_of_eq (by norm_num))

theorem sqrt5_le : √(5 : ℝ) ≤ (9 : ℝ) / 4 := by
  have : (5 : ℝ) ≤ ((9 : ℝ) / 4) ^ 2 := by norm_num
  have := Real.sqrt_le_sqrt this
  rwa [Real.sqrt_sq (by norm_num)] at this

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 from by norm_num, sqrt_sq (by norm_num)]

theorem sqrt_four_fifths_ge : (8 : ℝ) / 9 ≤ √((4 : ℝ) / 5) := by
  have hdiv : √((4 : ℝ) / 5) = 2 / √(5 : ℝ) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), sqrt_four]
  have hpos : (0 : ℝ) < √(5 : ℝ) := sqrt_pos.mpr (by norm_num)
  have hinv : (4 : ℝ) / 9 ≤ (√(5 : ℝ))⁻¹ := by
    have hle := sqrt5_le
    have : (√(5 : ℝ))⁻¹ ≥ (9 / 4)⁻¹ := (inv_le_inv₀ (by linarith) hpos).mpr hle
    simpa using this
  have h2 : (2 : ℝ) * (4 / 9) ≤ 2 / √(5 : ℝ) := by
    have hmul : (2 : ℝ) * (4 / 9) ≤ 2 * (√(5 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by norm_num)
    have : 2 / √(5 : ℝ) = 2 * (√(5 : ℝ))⁻¹ := by field_simp [ne_of_gt hpos]
    rwa [this]
  have hsimp : (2 : ℝ) * (4 / 9) = 8 / 9 := by norm_num
  rw [hdiv, ← hsimp]
  exact h2

/-! ## Signs of `N` and half-interval error -/

theorem Nfun_half : Nfun ((1 : ℝ) / 2) = 0 := by
  have heq : |((1 : ℝ) / 2) - 1| = (1 : ℝ) / 2 := by norm_num
  simp only [Nfun, heq, sub_self, mul_zero]

theorem Nfun_nonneg_left {υ : ℝ} (hυ0 : 0 ≤ υ) (hυ : υ ≤ 1 / 2) : 0 ≤ Nfun υ := by
  rcases eq_or_lt_of_le hυ0 with h0 | h0
  · subst h0
    simp [Nfun, Real.zero_rpow (by norm_num : (-((1 : ℝ) / 2)) ≠ 0),
      Real.zero_rpow (by norm_num : (-((1 : ℝ) / 3)) ≠ 0)]
  · rcases eq_or_lt_of_le hυ with h12 | h12
    · rw [h12, Nfun_half]
    · exact le_of_lt (N_pos_half h0 h12)

theorem Nw_of_nonpos {ε υ : ℝ} (hN : Nfun υ ≤ 0) :
    Nfun υ * Mweight ε υ = Nfun υ - |Nfun υ| * (Mweight ε υ - 1) := by
  have : |Nfun υ| = -Nfun υ := abs_of_nonpos hN
  simp [this]; ring

theorem absN_eq_half {υ : ℝ} (hυ : (1 : ℝ) / 2 ≤ υ) (hυ1 : υ < 1) :
    |Nfun υ| = betaFun υ - υ ^ (-((5 : ℝ) / 6)) := by
  have hN := N_eq_unit (lt_of_lt_of_le (by norm_num) hυ) hυ1
  have habs : |Nfun υ| = -(Nfun υ) := abs_of_nonpos (N_nonpos_half_one hυ hυ1)
  calc
    |Nfun υ| = -(Nfun υ) := habs
    _ = -(υ ^ (-((5 : ℝ) / 6)) - betaFun υ) := by rw [hN]
    _ = betaFun υ - υ ^ (-((5 : ℝ) / 6)) := by ring

theorem half_pow_neg_half : ((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2)) = √2 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_one]
  have hp : √(2 : ℝ) ≠ 0 := ne_of_gt (sqrt_pos.mpr (by norm_num))
  field_simp [hp]

theorem absN_le_half {υ : ℝ} (hυ : (1 : ℝ) / 2 ≤ υ) (hυ1 : υ < 1) :
    |Nfun υ| ≤ √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6)) := by
  rw [absN_eq_half hυ hυ1]
  have hυ0 : 0 < υ := lt_of_lt_of_le (by norm_num) hυ
  have hpow : υ ^ (-((1 : ℝ) / 2)) ≤ √2 := by
    have hle : υ ^ (-((1 : ℝ) / 2)) ≤ ((1 : ℝ) / 2) ^ (-((1 : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hυ (by norm_num)
    rwa [half_pow_neg_half] at hle
  have hnn : 0 ≤ (1 - υ) ^ (-(1 : ℝ) / 3) :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
  simp only [betaFun]
  rw [hneg]
  nlinarith

theorem intervalIntegrable_absN_half :
    IntervalIntegrable (fun υ : ℝ => |Nfun υ|) volume ((1 : ℝ) / 2) 1 :=
  intervalIntegrable_N_unit.abs.mono (by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl) le_rfl

noncomputable def kappaN : ℝ := ∫ υ in ((1 : ℝ) / 2)..1, |Nfun υ|

theorem half_pow_sixth : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ (-((1 : ℝ) / 6)) := by
  have h : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := one_div _
  rw [h, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  exact (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 6)).symm

theorem half_pow_two_thirds :
    ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  have h : (1 : ℝ) / 2 = (2 : ℝ)⁻¹ := one_div _
  rw [h, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  exact (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) ((2 : ℝ) / 3)).symm

theorem integral_rpow_neg_five_sixths_half :
    (∫ υ in ((1 : ℝ) / 2)..1, υ ^ (-((5 : ℝ) / 6))) =
      6 * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) := by
  have h := integral_rpow (r := -((5 : ℝ) / 6)) (a := (1 : ℝ) / 2) (b := (1 : ℝ))
    (Or.inl (by norm_num : (-1 : ℝ) < -((5 : ℝ) / 6)))
  have hden : -((5 : ℝ) / 6) + 1 = (1 : ℝ) / 6 := by ring
  have h1 : (1 : ℝ) ^ ((1 : ℝ) / 6) = 1 := Real.one_rpow _
  have hne : (1 : ℝ) / 6 ≠ 0 := by norm_num
  calc
    (∫ υ in ((1 : ℝ) / 2)..1, υ ^ (-((5 : ℝ) / 6)))
        = ((1 : ℝ) ^ (-((5 : ℝ) / 6) + 1) -
            ((1 : ℝ) / 2) ^ (-((5 : ℝ) / 6) + 1)) /
          (-((5 : ℝ) / 6) + 1) := h
    _ = (1 ^ ((1 : ℝ) / 6) - ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6)) / ((1 : ℝ) / 6) := by
        rw [hden]
    _ = (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) / ((1 : ℝ) / 6) := by
        rw [h1, half_pow_sixth]
    _ = 6 * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) := by
        field_simp [hne]; ring

theorem kappaN_num_le :
    √2 * ((3 / 2) * ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) -
      6 * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) ≤ (4 : ℝ) / 5 := by
  rw [half_pow_two_thirds]
  have hsqrt := sqrt2_le
  have h23 := two_pow_neg_two_thirds_le
  have h16 := two_pow_neg_sixth_le
  have hnn23 : 0 ≤ (2 : ℝ) ^ (-((2 : ℝ) / 3)) :=
    Real.rpow_nonneg (by norm_num) _
  have hnn16 : 0 ≤ (2 : ℝ) ^ (-((1 : ℝ) / 6)) :=
    Real.rpow_nonneg (by norm_num) _
  have h1 : √2 * (3 / 2) * (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤
      (99 : ℝ) / 70 * (3 / 2) * (16 / 25) := by
    nlinarith [hsqrt, h23, hnn23]
  have h2 : (99 : ℝ) / 70 * (3 / 2) * (16 / 25) = (2376 : ℝ) / 1750 := by
    norm_num
  have h3 : 6 * (2 : ℝ) ^ (-((1 : ℝ) / 6)) ≤ 6 * ((9 : ℝ) / 10) := by
    nlinarith [h16]
  have h4 : √2 * (3 / 2) * (2 : ℝ) ^ (-((2 : ℝ) / 3)) -
      6 + 6 * (2 : ℝ) ^ (-((1 : ℝ) / 6)) ≤
        (2376 : ℝ) / 1750 - 6 + 6 * (9 / 10) := by
    nlinarith [h1, h3]
  have h5 : (2376 : ℝ) / 1750 - 6 + 6 * (9 / 10) ≤ (4 : ℝ) / 5 := by
    norm_num
  have hrew : √2 * ((3 / 2) * (2 : ℝ) ^ (-((2 : ℝ) / 3))) -
      6 * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) =
        √2 * (3 / 2) * (2 : ℝ) ^ (-((2 : ℝ) / 3)) - 6 +
          6 * (2 : ℝ) ^ (-((1 : ℝ) / 6)) := by ring
  linarith [hrew, h4, h5]

theorem kappaN_le : kappaN ≤ (4 : ℝ) / 5 := by
  have hab : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hf := intervalIntegrable_absN_half
  have hb := intervalIntegrable_one_sub_neg_third
  have hr := intervalIntegrable_rpow_neg_five_sixths.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl) le_rfl
  have hbound : IntervalIntegrable
      (fun υ : ℝ => √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6)))
      volume ((1 : ℝ) / 2) 1 :=
    (hb.const_mul √2).sub hr
  have hμ : volume.restrict (Ioc ((1 : ℝ) / 2 : ℝ) 1) =
      volume.restrict (Ioo ((1 : ℝ) / 2 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hfI : IntegrableOn (fun υ : ℝ => |Nfun υ|) (Ioc ((1 : ℝ) / 2) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf
  have hgI : IntegrableOn
      (fun υ : ℝ => √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6)))
      (Ioc ((1 : ℝ) / 2) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hae : (fun υ : ℝ => |Nfun υ|) ≤ᵐ[volume.restrict (Ioc ((1 : ℝ) / 2) 1)]
      (fun υ : ℝ => √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6))) := by
    rw [hμ]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun υ hυ =>
      absN_le_half (le_of_lt hυ.1) hυ.2
  have hIoo := integral_mono_ae hfI hgI hae
  have hκ : kappaN = ∫ υ in Ioc ((1 : ℝ) / 2) 1, |Nfun υ| := by
    simp only [kappaN]
    exact intervalIntegral.integral_of_le hab
  have hR : (∫ υ in ((1 : ℝ) / 2)..1,
        √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6))) =
      ∫ υ in Ioc ((1 : ℝ) / 2) 1,
        √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6)) :=
    intervalIntegral.integral_of_le hab
  have hsplit := intervalIntegral.integral_sub (hb.const_mul √2) hr
  have hrval := integral_rpow_neg_five_sixths_half
  calc
    kappaN = ∫ υ in Ioc ((1 : ℝ) / 2) 1, |Nfun υ| := hκ
    _ ≤ ∫ υ in Ioc ((1 : ℝ) / 2) 1,
          √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6)) := hIoo
    _ = ∫ υ in ((1 : ℝ) / 2)..1,
          √2 * (1 - υ) ^ (-(1 : ℝ) / 3) - υ ^ (-((5 : ℝ) / 6)) := hR.symm
    _ = √2 * (∫ υ in ((1 : ℝ) / 2)..1, (1 - υ) ^ (-(1 : ℝ) / 3)) -
          ∫ υ in ((1 : ℝ) / 2)..1, υ ^ (-((5 : ℝ) / 6)) := by
            rw [hsplit, intervalIntegral.integral_const_mul]
    _ = √2 * ((3 / 2) * ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3)) -
          6 * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 6))) := by
            have hinter' :
                (∫ υ in ((1 : ℝ) / 2)..1, (1 - υ) ^ (-(1 : ℝ) / 3)) =
                  (3 / 2) * ((1 : ℝ) / 2) ^ ((2 : ℝ) / 3) := by
              have h := intervalIntegral.integral_comp_sub_left
                (f := fun u : ℝ => u ^ (-(1 : ℝ) / 3)) (d := (1 : ℝ))
                (a := (1 : ℝ) / 2) (b := (1 : ℝ))
              have h1 : (1 : ℝ) - 1 = 0 := by ring
              have h2 : (1 : ℝ) - (1 / 2) = 1 / 2 := by ring
              rw [h1, h2] at h
              have hr := integral_rpow (r := -(1 : ℝ) / 3) (a := (0 : ℝ)) (b := (1 : ℝ) / 2)
                (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
              have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 3 + 1) = 0 := by
                have : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
                rw [this, Real.zero_rpow (by norm_num)]
              have hden : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
              rw [h, hr, h0, hden]
              field_simp
              ring
            rw [hinter', hrval]
    _ ≤ (4 : ℝ) / 5 := kappaN_num_le

theorem cont_Mweight {ε a b : ℝ} (hε : 0 < ε) (_ha : 0 ≤ a) (hb : b * ε < 1)
    (hab : a ≤ b) :
    ContinuousOn (Mweight ε) (uIcc a b) := by
  rw [uIcc_of_le hab]
  unfold Mweight
  apply ContinuousOn.rpow_const (by fun_prop)
  intro υ hυ
  exact Or.inl (by nlinarith [hε.le, hυ.1, hυ.2, _ha, hb])

theorem Mweight_sub_one_eq {ε υ : ℝ} (hs0 : 0 ≤ ε * υ) (hs1 : ε * υ < 1) :
    Mweight ε υ - 1 = (ε * υ) * k (ε * υ) :=
  one_sub_inv_sqrt_identity hs0 hs1

theorem E_half_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    (∫ υ in ((1 : ℝ) / 2)..1, |Nfun υ| * (Mweight ε υ - 1)) ≤
      (7 : ℝ) / 10 * ε ^ ((5 : ℝ) / 6) := by
  have hab : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hN := intervalIntegrable_absN_half
  have hW : ContinuousOn (fun υ : ℝ => Mweight ε υ - 1) (uIcc ((1 : ℝ) / 2) 1) :=
    (cont_Mweight hε0 (by norm_num) (by nlinarith) hab).sub continuousOn_const
  have hf := hN.mul_continuousOn hW
  have hden : (8 : ℝ) / 9 ≤ √(1 - ε) :=
    le_trans sqrt_four_fifths_ge (Real.sqrt_le_sqrt (by linarith : (4 : ℝ) / 5 ≤ 1 - ε))
  have hk : k ε ≤ (9 : ℝ) / 8 := by
    simp only [k]
    have hypos : 0 < √(1 - ε) := sqrt_pos.mpr (by linarith)
    have hge : √(1 - ε) ≤ √(1 - ε) + (√(1 - ε)) ^ 2 := by
      nlinarith [sq_nonneg (√(1 - ε))]
    have h1 : 1 / (√(1 - ε) + (√(1 - ε)) ^ 2) ≤ 1 / √(1 - ε) :=
      one_div_le_one_div_of_le hypos hge
    have h2 : 1 / √(1 - ε) ≤ (9 : ℝ) / 8 :=
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8 / 9) hden).trans_eq
        (by norm_num)
    exact h1.trans h2
  have hw1 : Mweight ε 1 - 1 ≤ (9 : ℝ) / 8 * ε := by
    have hid := Mweight_sub_one_eq (mul_nonneg hε0.le (by norm_num : (0 : ℝ) ≤ 1))
      (by linarith : ε * (1 : ℝ) < 1)
    have : (ε * 1) * k ε ≤ (9 / 8) * ε := by nlinarith [hk, hε0.le]
    simpa [hid] using this
  have hwmono : ∀ υ ∈ Icc ((1 : ℝ) / 2) 1, Mweight ε υ - 1 ≤ (9 : ℝ) / 8 * ε := by
    intro υ hυ
    have hx : 0 < 1 - ε := by linarith
    have hxy : 1 - ε ≤ 1 - ε * υ := by nlinarith [hε0.le, hυ.1, hυ.2]
    have hMw : Mweight ε υ ≤ Mweight ε 1 := by
      simp only [Mweight]
      have hx1 : 0 < 1 - ε * (1 : ℝ) := by nlinarith
      have hxy : 1 - ε * (1 : ℝ) ≤ 1 - ε * υ := by nlinarith [hε0.le, hυ.1, hυ.2]
      exact Real.rpow_le_rpow_of_exponent_nonpos hx1 hxy (by norm_num)
    linarith [hw1]
  have hg := hN.const_mul ((9 : ℝ) / 8 * ε)
  have hmono :=
    intervalIntegral.integral_mono_on hab hf hg fun υ hυ => by
      have hnn : 0 ≤ |Nfun υ| := abs_nonneg _
      have hw0 : 0 ≤ Mweight ε υ - 1 := by
        have : (1 : ℝ) ≤ Mweight ε υ :=
          Mweight_ge_one hε0 (le_trans (by norm_num) hυ.1) (by nlinarith [hυ.2, hε])
        linarith
      have := mul_le_mul_of_nonneg_left (hwmono υ hυ) hnn
      simpa [mul_comm ((9 : ℝ) / 8 * ε)] using this
  have hmul :
      (∫ υ in ((1 : ℝ) / 2)..1, ((9 : ℝ) / 8 * ε) * |Nfun υ|) =
        ((9 : ℝ) / 8 * ε) * kappaN := by
    simp only [kappaN]
    exact intervalIntegral.integral_const_mul _ _
  have hεpow : ε ≤ (10 : ℝ) / 13 * ε ^ ((5 : ℝ) / 6) := by
    have : ε = ε ^ ((1 : ℝ) / 6) * ε ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add hε0]; norm_num
    have hep : ε ^ ((1 : ℝ) / 6) ≤ (10 : ℝ) / 13 :=
      le_trans (Real.rpow_le_rpow hε0.le hε (by norm_num)) fifth_pow_sixth_le
    nlinarith [Real.rpow_nonneg hε0.le ((5 : ℝ) / 6), hep]
  have hcoeff : ((9 : ℝ) / 8 * ε) * kappaN ≤ (7 : ℝ) / 10 * ε ^ ((5 : ℝ) / 6) := by
    nlinarith [kappaN_le, hεpow, hε0.le, Real.rpow_nonneg hε0.le ((5 : ℝ) / 6)]
  exact (hmono.trans_eq hmul).trans hcoeff

/-! ## `m₁ = ∫₀¹ s (1-s²)^{-5/6} ds = 3` via `φ(s)=s²` -/

noncomputable def m1Fun (s : ℝ) : ℝ := s * m0Fun s
noncomputable def m1 : ℝ := ∫ s in (0 : ℝ)..1, m1Fun s

theorem m1Fun_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ m1Fun s :=
  mul_nonneg hs0 (Real.rpow_nonneg (by nlinarith [sq_nonneg s, hs0, hs1]) _)

theorem m1Fun_le_m0 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : m1Fun s ≤ m0Fun s :=
  mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [sq_nonneg s, hs0, hs1]) _) hs1

theorem intervalIntegrable_m1 : IntervalIntegrable m1Fun volume 0 1 := by
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  have hbound := intervalIntegrable_m0
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn m0Fun (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable m1Fun (volume.restrict (Ioc 0 1)) := by
    have hc : ContinuousOn m1Fun (Ioo (0 : ℝ) 1) :=
      continuousOn_id.mul cont_m0Fun_oo
    have hμ : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [hμ]
  have hnorm : ∀ᵐ s ∂volume.restrict (Ioc 0 1), ‖m1Fun s‖ ≤ m0Fun s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have hle := m1Fun_le_m0 (le_of_lt hs.1) hs.2
    have hnn := m1Fun_nonneg (le_of_lt hs.1) hs.2
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hle
  exact hg.mono' hmeas hnorm

theorem intervalIntegrable_one_sub_neg_five_sixths_unit :
    IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6))) volume 0 1 := by
  have hL : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6)))
      volume 0 (1 / 2) := by
    have hc : ContinuousOn (fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6)))
        (uIcc (0 : ℝ) (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      apply ContinuousOn.rpow_const (by fun_prop)
      intro u hu
      exact Or.inl (by linarith [hu.2])
    exact hc.intervalIntegrable
  exact hL.trans intervalIntegrable_one_sub_neg_five_sixths

theorem integral_one_sub_neg_five_sixths_unit :
    (∫ u in (0 : ℝ)..1, (1 - u) ^ (-((5 : ℝ) / 6))) = 6 := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun v : ℝ => v ^ (-((5 : ℝ) / 6))) (d := (1 : ℝ)) (a := (0 : ℝ)) (b := 1)
  have h0 : (1 : ℝ) - 1 = 0 := by ring
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  rw [h0, h1] at h
  exact h.trans integral_rpow_neg_five_sixths

theorem m1_upto {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∫ s in (0 : ℝ)..a, m1Fun s) =
      (1 / 2) * ∫ u in (0 : ℝ)..(a ^ 2), (1 - u) ^ (-((5 : ℝ) / 6)) := by
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have ha21 : a ^ 2 < 1 := by nlinarith [ha0, ha1]
  have hf : ∀ x ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := fun x _ => by
    have h := hasDerivAt_pow (n := 2) x
    convert h using 1
    ring
  have hf' : ContinuousOn (fun x : ℝ => 2 * x) (uIcc (0 : ℝ) a) := by
    fun_prop
  have hg : ContinuousOn (fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6)))
      ((fun s : ℝ => s ^ 2) '' uIcc (0 : ℝ) a) := by
    have him : (fun s : ℝ => s ^ 2) '' uIcc (0 : ℝ) a ⊆ uIcc (0 : ℝ) (a ^ 2) := by
      rw [uIcc_of_le ha0, uIcc_of_le ha2]
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨sq_nonneg x, (sq_le_sq₀ hx.1 ha0).mpr hx.2⟩
    refine (ContinuousOn.rpow_const (by fun_prop) fun u hu => ?_).mono him
    rw [uIcc_of_le ha2] at hu
    exact Or.inl (by linarith [hu.2, ha21])
  have hcomp :=
    intervalIntegral.integral_comp_mul_deriv' (f := fun s : ℝ => s ^ 2)
      (f' := fun x : ℝ => 2 * x)
      (g := fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6))) hf hf' hg
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) a,
      (1 - s ^ 2) ^ (-((5 : ℝ) / 6)) * (2 * s) = (2 : ℝ) * m1Fun s := by
    intro s _
    simp only [m1Fun, m0Fun]
    ring
  have hrew :
      (∫ s in (0 : ℝ)..a, (1 - s ^ 2) ^ (-((5 : ℝ) / 6)) * (2 * s)) =
        2 * ∫ s in (0 : ℝ)..a, m1Fun s := by
    have hmul :
        (∫ s in (0 : ℝ)..a, (2 : ℝ) * m1Fun s) =
          2 * ∫ s in (0 : ℝ)..a, m1Fun s :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul]
    exact intervalIntegral.integral_congr hcongr
  have hcomp' :
      (∫ s in (0 : ℝ)..a, (1 - s ^ 2) ^ (-((5 : ℝ) / 6)) * (2 * s)) =
        ∫ u in (0 : ℝ)..(a ^ 2), (1 - u) ^ (-((5 : ℝ) / 6)) := by
    simpa [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hcomp
  linarith [hcomp', hrew]

set_option maxHeartbeats 800000 in
theorem m1_eq_three : m1 = 3 := by
  have hzero : m1 - 3 = 0 := by
    refine eq_zero_of_le_nat_sixth (C := (20 : ℝ)) (by norm_num) ?_
    intro n hn
    have hn0 : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn)
    have hη : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
    have hη1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (2 : ℕ) ≤ 4) hn)
      have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      simpa using this
    have ha : (0 : ℝ) ≤ 1 - (n : ℝ)⁻¹ := by linarith
    have ha1 : 1 - (n : ℝ)⁻¹ < 1 := by linarith
    have hupto := m1_upto ha ha1
    have h0 : IntervalIntegrable m1Fun volume 0 (1 - (n : ℝ)⁻¹) :=
      intervalIntegrable_m1.mono (by
        rw [uIcc_of_le ha, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc le_rfl (by linarith)) le_rfl
    have h1 : IntervalIntegrable m1Fun volume (1 - (n : ℝ)⁻¹) 1 :=
      intervalIntegrable_m1.mono (by
        rw [uIcc_of_le (by linarith : 1 - (n : ℝ)⁻¹ ≤ 1),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc (by linarith) le_rfl) le_rfl
    have hsplit := integral_add_adjacent_intervals h0 h1
    have hR : |∫ s in (1 - (n : ℝ)⁻¹)..1, m1Fun s| ≤ 6 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) := by
      have hab : 1 - (n : ℝ)⁻¹ ≤ 1 := by linarith
      have hb := intervalIntegrable_one_sub_neg_five_sixths.mono (by
        rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
        exact Icc_subset_Icc (by linarith) le_rfl) le_rfl
      have hmono :
          (∫ s in (1 - (n : ℝ)⁻¹)..1, |m1Fun s|) ≤
            ∫ s in (1 - (n : ℝ)⁻¹)..1, (1 - s) ^ (-((5 : ℝ) / 6)) := by
        refine intervalIntegral.integral_mono_on hab h1.abs hb fun s hs => ?_
        have hs0 : 0 ≤ s := le_trans (by linarith) hs.1
        have hnn := m1Fun_nonneg hs0 hs.2
        have hle := m1Fun_le_m0 hs0 hs.2
        rw [abs_of_nonneg hnn]
        rcases eq_or_lt_of_le hs.2 with h1s | h1s
        · subst h1s
          simp only [m1Fun, m0Fun, one_mul, one_pow, sub_self,
            Real.zero_rpow (by norm_num : (-((5 : ℝ) / 6)) ≠ 0)]
          exact le_rfl
        · exact le_trans hle (m0Fun_le_one_sub hs0 h1s)
      have habs :
          |∫ s in (1 - (n : ℝ)⁻¹)..1, m1Fun s| ≤
            ∫ s in (1 - (n : ℝ)⁻¹)..1, |m1Fun s| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      have hinter := integral_one_sub_neg_five_sixths hab
      have : 1 - (1 - (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by ring
      rw [this] at hinter
      linarith [habs, hmono, hinter]
    have hL : |(∫ s in (0 : ℝ)..(1 - (n : ℝ)⁻¹), m1Fun s) - 3| ≤
        6 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) := by
      have ha2 : (1 - (n : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith
      have hfull := integral_one_sub_neg_five_sixths_unit
      have hA : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6)))
          volume 0 ((1 - (n : ℝ)⁻¹) ^ 2) :=
        intervalIntegrable_one_sub_neg_five_sixths_unit.mono (by
          rw [uIcc_of_le (sq_nonneg _), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Icc_subset_Icc le_rfl ha2) le_rfl
      have hB : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-((5 : ℝ) / 6)))
          volume ((1 - (n : ℝ)⁻¹) ^ 2) 1 :=
        intervalIntegrable_one_sub_neg_five_sixths_unit.mono (by
          rw [uIcc_of_le ha2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Icc_subset_Icc (sq_nonneg _) le_rfl) le_rfl
      have hadd := integral_add_adjacent_intervals hA hB
      have hgap : 1 - (1 - (n : ℝ)⁻¹) ^ 2 ≤ 2 * (n : ℝ)⁻¹ := by nlinarith
      have hinter := integral_one_sub_neg_five_sixths ha2
      have hrew : |(1 / 2) * (∫ u in (0 : ℝ)..((1 - (n : ℝ)⁻¹) ^ 2),
            (1 - u) ^ (-((5 : ℝ) / 6))) - 3| =
          (1 / 2) * |∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
            (1 - u) ^ (-((5 : ℝ) / 6))| := by
        have h3 : (1 / 2) * (∫ u in (0 : ℝ)..1, (1 - u) ^ (-((5 : ℝ) / 6))) = 3 := by
          rw [hfull]; ring
        have hnn : 0 ≤ ∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
            (1 - u) ^ (-((5 : ℝ) / 6)) :=
          intervalIntegral.integral_nonneg ha2 fun u hu =>
            Real.rpow_nonneg (by linarith [hu.2]) _
        have hsum :
            (1 / 2) * (∫ u in (0 : ℝ)..((1 - (n : ℝ)⁻¹) ^ 2),
              (1 - u) ^ (-((5 : ℝ) / 6))) +
            (1 / 2) * (∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
              (1 - u) ^ (-((5 : ℝ) / 6))) = 3 := by
          rw [← mul_add, hadd, h3]
        have hdiff :
            (1 / 2) * (∫ u in (0 : ℝ)..((1 - (n : ℝ)⁻¹) ^ 2),
              (1 - u) ^ (-((5 : ℝ) / 6))) - 3 =
            -((1 / 2) * ∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
              (1 - u) ^ (-((5 : ℝ) / 6))) := by
          linarith [hsum]
        rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hnn),
          abs_of_nonneg hnn]
      have hbd : |∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
          (1 - u) ^ (-((5 : ℝ) / 6))| ≤ 6 * (2 * (n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) := by
        have hnn : 0 ≤ ∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
            (1 - u) ^ (-((5 : ℝ) / 6)) :=
          intervalIntegral.integral_nonneg ha2 fun u hu =>
            Real.rpow_nonneg (by linarith [hu.2]) _
        rw [abs_of_nonneg hnn, hinter]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by nlinarith) hgap (by norm_num)) (by norm_num)
      have h2 : (2 * (n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) ≤ 2 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (Nat.cast_nonneg n))]
        nlinarith [two_sixth_le_two,
          Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ((1 : ℝ) / 6)]
      rw [hupto]
      have hscale : (1 / 2) * (6 * (2 * (n : ℝ)⁻¹) ^ ((1 : ℝ) / 6)) ≤
          6 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) := by
        nlinarith [h2, Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ((1 : ℝ) / 6)]
      calc
        |(1 / 2) * (∫ u in (0 : ℝ)..((1 - (n : ℝ)⁻¹) ^ 2),
              (1 - u) ^ (-((5 : ℝ) / 6))) - 3|
            = (1 / 2) * |∫ u in ((1 - (n : ℝ)⁻¹) ^ 2)..1,
                (1 - u) ^ (-((5 : ℝ) / 6))| := hrew
        _ ≤ (1 / 2) * (6 * (2 * (n : ℝ)⁻¹) ^ ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_left hbd (by norm_num)
        _ ≤ 6 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) := hscale
    have hdiff : m1 - 3 =
        (∫ s in (0 : ℝ)..(1 - (n : ℝ)⁻¹), m1Fun s) - 3 +
          ∫ s in (1 - (n : ℝ)⁻¹)..1, m1Fun s := by
      simp only [m1]
      linarith [hsplit]
    have habs : |m1 - 3| ≤
        |(∫ s in (0 : ℝ)..(1 - (n : ℝ)⁻¹), m1Fun s) - 3| +
          |∫ s in (1 - (n : ℝ)⁻¹)..1, m1Fun s| := by
      rw [hdiff]
      exact abs_add _ _
    have hle : 6 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) + 6 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) ≤
        20 * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
      have hinv : ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      rw [hinv]
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-((1 : ℝ) / 6))]
    exact le_trans habs (le_trans (add_le_add hL hR) hle)
  linarith [hzero]

/-! ## `Φ` bound of Prop V1 (d) -/

noncomputable def PhiIntegrand (b s : ℝ) : ℝ := m0Fun s / (1 + b * s)

theorem Phi_le {c : ℝ} (hc0 : (4 : ℝ) / 5 ≤ c) (_hc1 : c ≤ 1) :
    (∫ s in (0 : ℝ)..1, PhiIntegrand (√c) s) ≤
      (m0 + √c * (m0 - 3)) / (1 + √c) := by
  set b := √c
  have hb0 : 0 ≤ b := sqrt_nonneg _
  have hb1 : 0 < 1 + b := by linarith
  have hf : IntervalIntegrable (PhiIntegrand b) volume 0 1 := by
    have hW : ContinuousOn (fun s : ℝ => (1 + b * s)⁻¹) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro s hs
      nlinarith [hb0, hs.1]
    have := intervalIntegrable_m0.mul_continuousOn hW
    simpa [PhiIntegrand, div_eq_mul_inv] using this
  have hmaj : IntervalIntegrable
      (fun s : ℝ => m0Fun s * ((1 + b)⁻¹ + b * (1 - s) / (1 + b))) volume 0 1 := by
    have h1 : IntervalIntegrable m0Fun volume 0 1 := intervalIntegrable_m0
    have h2 : IntervalIntegrable m1Fun volume 0 1 := intervalIntegrable_m1
    convert (h1.const_mul ((1 + b)⁻¹)).add
      ((h1.sub h2).const_mul (b / (1 + b))) using 1
    ext s
    simp only [m1Fun]
    field_simp [hb1.ne']
    ring
  have hmono :
      (∫ s in (0 : ℝ)..1, PhiIntegrand b s) ≤
        ∫ s in (0 : ℝ)..1,
          m0Fun s * ((1 + b)⁻¹ + b * (1 - s) / (1 + b)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hf hmaj fun s hs => ?_
    have hnn : 0 ≤ m0Fun s :=
      Real.rpow_nonneg (by nlinarith [sq_nonneg s, hs.1, hs.2]) _
    have hdiv := one_div_one_add_bs_le hb0 hs.1 hs.2
    have : PhiIntegrand b s = m0Fun s * (1 + b * s)⁻¹ := by
      simp only [PhiIntegrand]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hdiv hnn
  have hA : (∫ s in (0 : ℝ)..1,
        m0Fun s * ((1 + b)⁻¹ + b * (1 - s) / (1 + b))) =
      (1 + b)⁻¹ * m0 + (b / (1 + b)) * (m0 - m1) := by
    have h1 := intervalIntegrable_m0
    have h2 := intervalIntegrable_m1
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) 1,
        m0Fun s * ((1 + b)⁻¹ + b * (1 - s) / (1 + b)) =
          (1 + b)⁻¹ * m0Fun s + (b / (1 + b)) * (m0Fun s - m1Fun s) := by
      intro s _
      simp only [m1Fun]
      field_simp [hb1.ne']
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (h1.const_mul _) ((h1.sub h2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub h1 h2]
    simp only [m0, m1]
  have hm1 : m1 = 3 := m1_eq_three
  rw [hm1] at hA
  have hform : (m0 + b * (m0 - 3)) / (1 + b) =
      (1 + b)⁻¹ * m0 + (b / (1 + b)) * (m0 - 3) := by
    field_simp [hb1.ne']
    try ring
  calc
    (∫ s in (0 : ℝ)..1, PhiIntegrand b s)
        ≤ ∫ s in (0 : ℝ)..1,
            m0Fun s * ((1 + b)⁻¹ + b * (1 - s) / (1 + b)) := hmono
    _ = (1 + b)⁻¹ * m0 + (b / (1 + b)) * (m0 - 3) := hA
    _ = (m0 + b * (m0 - 3)) / (1 + b) := hform.symm

theorem Phi_le_num {c : ℝ} (hc0 : (4 : ℝ) / 5 ≤ c) (hc1 : c ≤ 1) :
    (∫ s in (0 : ℝ)..1, PhiIntegrand (√c) s) ≤ (226 : ℝ) / 100 := by
  have hb : (8 : ℝ) / 9 ≤ √c :=
    le_trans sqrt_four_fifths_ge (Real.sqrt_le_sqrt hc0)
  have hΦ := Phi_le hc0 hc1
  have hm0 := m0_le
  have hb1 : 0 < 1 + √c := by positivity
  have hL : (m0 + √c * (m0 - 3)) / (1 + √c) = (m0 - 3) + 3 / (1 + √c) := by
    field_simp [hb1.ne']; ring
  have hR : (m0 + (8 / 9) * (m0 - 3)) / (1 + 8 / 9) =
      (m0 - 3) + 3 / (1 + 8 / 9) := by
    field_simp; ring
  have hdec : 3 / (1 + √c) ≤ 3 / (1 + 8 / 9) :=
    div_le_div_of_nonneg_left (by norm_num)
      (by norm_num : (0 : ℝ) < 1 + 8 / 9) (by linarith [hb])
  have hf : (m0 + √c * (m0 - 3)) / (1 + √c) ≤
      (m0 + (8 / 9) * (m0 - 3)) / (1 + 8 / 9) := by
    rw [hL, hR]; linarith [hdec]
  have hnum : (m0 + (8 / 9) * (m0 - 3)) / (1 + 8 / 9) ≤ (226 : ℝ) / 100 := by
    have hden : (1 : ℝ) + 8 / 9 = 17 / 9 := by norm_num
    rw [hden]
    have hnum' : m0 + (8 / 9) * (m0 - 3) ≤
        (367 : ℝ) / 100 + (8 / 9) * (67 / 100) := by
      nlinarith [hm0]
    have hcmp : (367 : ℝ) / 100 + (8 / 9) * (67 / 100) ≤
        (226 : ℝ) / 100 * (17 / 9) := by norm_num
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 17 / 9)).mpr (le_trans hnum' hcmp)
  linarith [hΦ, hf, hnum]

/-! ## Integrability of `N · Mweight` -/

theorem intervalIntegrable_N_weight_left {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => Nfun υ * Mweight ε υ) volume 0 ((1 : ℝ) / 2) := by
  have hW : ContinuousOn (Mweight ε) (uIcc (0 : ℝ) (1 / 2)) :=
    cont_Mweight hε0 (by norm_num) (by nlinarith) (by norm_num)
  exact (intervalIntegrable_N_unit.mono (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl (by norm_num)) le_rfl).mul_continuousOn hW

theorem intervalIntegrable_N_weight_half {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => Nfun υ * Mweight ε υ) volume ((1 : ℝ) / 2) 1 := by
  have hW : ContinuousOn (Mweight ε) (uIcc ((1 : ℝ) / 2) 1) :=
    cont_Mweight hε0 (by norm_num) (by nlinarith) (by norm_num)
  exact (intervalIntegrable_N_unit.mono (by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl) le_rfl).mul_continuousOn hW

theorem intervalIntegrable_N_weight_mid {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => Nfun υ * Mweight ε υ) volume 1 (1 / (2 * ε)) := by
  have hle : (1 : ℝ) ≤ 1 / (2 * ε) := by
    have : (2 : ℝ) * ε ≤ 1 := by nlinarith
    exact (one_le_div₀ (by positivity)).mpr this
  have hW : ContinuousOn (Mweight ε) (uIcc (1 : ℝ) (1 / (2 * ε))) :=
    cont_Mweight hε0 (by norm_num)
      (by
        have : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp; ring
        nlinarith) hle
  exact (intervalIntegrable_N_from_one hle).mul_continuousOn hW

theorem intervalIntegrable_Mweight_tail {ε : ℝ} (hε0 : 0 < ε) (_hε : ε ≤ 1 / 5) :
    IntervalIntegrable (Mweight ε) volume (1 / (2 * ε)) (1 / ε) := by
  have hab : 1 / (2 * ε) ≤ 1 / ε :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 (1 / (2 * ε)) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := (hr.const_mul (ε ^ (-((1 : ℝ) / 2)))).comp_sub_left (1 / ε)
  have e1 : 1 / ε - (0 : ℝ) = 1 / ε := sub_zero _
  have e2 : 1 / ε - 1 / (2 * ε) = 1 / (2 * ε) := by field_simp; ring
  rw [e1, e2] at h'
  rw [intervalIntegrable_iff] at h' ⊢
  rw [uIoc_comm] at h'
  refine h'.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun υ hυ => ?_
  have hI : υ ∈ Ioc (1 / (2 * ε)) (1 / ε) := by
    have : Ι (1 / (2 * ε)) (1 / ε) = Ioc (1 / (2 * ε)) (1 / ε) := uIoc_of_le hab
    rwa [this] at hυ
  have heq : 1 - ε * υ = ε * (1 / ε - υ) := by field_simp; try ring
  have hnn : 0 ≤ 1 / ε - υ := sub_nonneg.mpr hI.2
  simp only [Mweight, heq]
  rw [Real.mul_rpow hε0.le hnn]

theorem intervalIntegrable_N_weight_tail {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => Nfun υ * Mweight ε υ)
      volume (1 / (2 * ε)) (1 / ε) := by
  have hab : 1 / (2 * ε) ≤ 1 / ε :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h1 : (1 : ℝ) < 1 / (2 * ε) := by
    have : (2 : ℝ) * ε < 1 := by nlinarith
    exact (one_lt_div (by positivity)).mpr this
  have hN : ContinuousOn Nfun (uIcc (1 / (2 * ε)) (1 / ε)) :=
    cont_N_gt_one h1 hab
  have hM := intervalIntegrable_Mweight_tail hε0 hε
  have hprod := hM.mul_continuousOn hN
  convert hprod using 1
  ext υ; ring

theorem intervalIntegrable_Ehalf {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
      volume ((1 : ℝ) / 2) 1 := by
  have hN := intervalIntegrable_absN_half
  have hW : ContinuousOn (fun υ : ℝ => Mweight ε υ - 1) (uIcc ((1 : ℝ) / 2) 1) :=
    (cont_Mweight hε0 (by norm_num) (by nlinarith) (by norm_num)).sub continuousOn_const
  exact hN.mul_continuousOn hW

theorem intervalIntegrable_Eone_mid {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
      volume 1 (1 / (2 * ε)) := by
  have hle : (1 : ℝ) ≤ 1 / (2 * ε) := by
    have : (2 : ℝ) * ε ≤ 1 := by nlinarith
    exact (one_le_div₀ (by positivity)).mpr this
  have hN := (intervalIntegrable_N_from_one hle).abs
  have hW : ContinuousOn (fun υ : ℝ => Mweight ε υ - 1)
      (uIcc (1 : ℝ) (1 / (2 * ε))) :=
    (cont_Mweight hε0 (by norm_num)
        (by
          have : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp; ring
          nlinarith) hle).sub continuousOn_const
  exact hN.mul_continuousOn hW

theorem intervalIntegrable_Eone_tail {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
      volume (1 / (2 * ε)) (1 / ε) := by
  have hab : 1 / (2 * ε) ≤ 1 / ε :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h1 : (1 : ℝ) < 1 / (2 * ε) := by
    have : (2 : ℝ) * ε < 1 := by nlinarith
    exact (one_lt_div (by positivity)).mpr this
  have hN := (intervalIntegrable_N_from_one (by linarith : (1 : ℝ) ≤ 1 / ε)).mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 / ε)]
      exact Icc_subset_Icc (le_of_lt h1) le_rfl) le_rfl
  have hNw := intervalIntegrable_N_weight_tail hε0 hε
  have hdiff := hN.sub hNw
  refine hdiff.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun υ hυ => ?_
  have hI : υ ∈ Ioc (1 / (2 * ε)) (1 / ε) := by
    rwa [uIoc_of_le hab] at hυ
  have hυ1 : 1 < υ := lt_of_lt_of_le h1 (le_of_lt hI.1)
  have hNle : Nfun υ ≤ 0 := N_nonpos_of_one_le hυ1
  have h := Nw_of_nonpos (ε := ε) hNle
  have : Nfun υ - Nfun υ * Mweight ε υ =
      |Nfun υ| * (Mweight ε υ - 1) := by
    rw [h]; ring
  exact this

theorem intervalIntegrable_Eone {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
      volume 1 (1 / ε) :=
  (intervalIntegrable_Eone_mid hε0 hε).trans (intervalIntegrable_Eone_tail hε0 hε)

theorem ae_Nw_eq_half {ε : ℝ} :
    ∀ᵐ υ ∂volume, υ ∈ Ι ((1 : ℝ) / 2) 1 →
      Nfun υ * Mweight ε υ =
        Nfun υ - |Nfun υ| * (Mweight ε υ - 1) := by
  have hI : Ι ((1 : ℝ) / 2) 1 = Ioc ((1 : ℝ) / 2) 1 :=
    uIoc_of_le (by norm_num)
  rw [hI, ← ae_restrict_iff' measurableSet_Ioc]
  have hμ : volume.restrict (Ioc ((1 : ℝ) / 2 : ℝ) 1) =
      volume.restrict (Ioo ((1 : ℝ) / 2 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hμ]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun υ hυ =>
    Nw_of_nonpos (N_nonpos_half_one (le_of_lt hυ.1) hυ.2)

theorem ae_Nw_eq_tail {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    ∀ᵐ υ ∂volume, υ ∈ Ι (1 : ℝ) (1 / ε) →
      Nfun υ * Mweight ε υ =
        Nfun υ - |Nfun υ| * (Mweight ε υ - 1) := by
  have hab : (1 : ℝ) ≤ 1 / ε := (one_le_div₀ hε0).mpr (by linarith)
  have hI : Ι (1 : ℝ) (1 / ε) = Ioc 1 (1 / ε) := uIoc_of_le hab
  rw [hI, ← ae_restrict_iff' measurableSet_Ioc]
  have hμ : volume.restrict (Ioc (1 : ℝ) (1 / ε)) =
      volume.restrict (Ioo (1 : ℝ) (1 / ε)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hμ]
  exact ae_restrict_of_forall_mem measurableSet_Ioo fun υ hυ =>
    Nw_of_nonpos (N_nonpos_of_one_le hυ.1)

theorem Mfun_decomp {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    Mfun ε ≥
      (∫ υ in (0 : ℝ)..(1 / ε), Nfun υ) -
        (∫ υ in ((1 : ℝ) / 2)..1, |Nfun υ| * (Mweight ε υ - 1)) -
          ∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1) := by
  have h01 := intervalIntegrable_N_weight_left hε0 hε
  have h12 := intervalIntegrable_N_weight_half hε0 hε
  have h1m := intervalIntegrable_N_weight_mid hε0 hε
  have hmt := intervalIntegrable_N_weight_tail hε0 hε
  have hN01 := intervalIntegrable_N_unit
  have hleε : (1 : ℝ) ≤ 1 / ε := (one_le_div₀ (a := (1 : ℝ)) hε0).mpr (by linarith)
  have hN1 := intervalIntegrable_N_from_one hleε
  have hE12 := intervalIntegrable_Ehalf hε0 hε
  have hE1 := intervalIntegrable_Eone hε0 hε
  have hNleft := hN01.mono (by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl (by norm_num)) le_rfl
  have hNhalf := hN01.mono (by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl) le_rfl
  have hwge : ∀ υ ∈ Icc (0 : ℝ) (1 / 2), (1 : ℝ) ≤ Mweight ε υ := fun υ hυ =>
    Mweight_ge_one hε0 hυ.1 (by nlinarith [hυ.2, hε])
  have hleft :
      (∫ υ in (0 : ℝ)..(1 / 2), Nfun υ) ≤
        ∫ υ in (0 : ℝ)..(1 / 2), Nfun υ * Mweight ε υ := by
    refine intervalIntegral.integral_mono_on (by norm_num) hNleft h01 fun υ hυ => ?_
    have hn := Nfun_nonneg_left hυ.1 hυ.2
    have hw := hwge υ hυ
    nlinarith
  have hhalf :
      (∫ υ in ((1 : ℝ) / 2)..1, Nfun υ * Mweight ε υ) =
        (∫ υ in ((1 : ℝ) / 2)..1, Nfun υ) -
          ∫ υ in ((1 : ℝ) / 2)..1, |Nfun υ| * (Mweight ε υ - 1) := by
    have hcongr := intervalIntegral.integral_congr_ae (ae_Nw_eq_half (ε := ε))
    have hsub := intervalIntegral.integral_sub hNhalf hE12
    linarith [hcongr, hsub]
  have htail :
      (∫ υ in (1 : ℝ)..(1 / ε), Nfun υ * Mweight ε υ) =
        (∫ υ in (1 : ℝ)..(1 / ε), Nfun υ) -
          ∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1) := by
    have hcongr := intervalIntegral.integral_congr_ae (ae_Nw_eq_tail hε0 hε)
    have hsub := intervalIntegral.integral_sub hN1 hE1
    linarith [hcongr, hsub]
  have hMsplit :
      Mfun ε =
        (∫ υ in (0 : ℝ)..(1 / 2), Nfun υ * Mweight ε υ) +
          (∫ υ in ((1 : ℝ) / 2)..1, Nfun υ * Mweight ε υ) +
            ∫ υ in (1 : ℝ)..(1 / ε), Nfun υ * Mweight ε υ := by
    have hadd := integral_add_adjacent_intervals h01 h12
    have hadd' := integral_add_adjacent_intervals (h01.trans h12) (h1m.trans hmt)
    simp only [Mfun]
    linarith
  have hNglue :
      (∫ υ in (0 : ℝ)..(1 / ε), Nfun υ) =
        (∫ υ in (0 : ℝ)..(1 / 2), Nfun υ) +
          (∫ υ in ((1 : ℝ) / 2)..1, Nfun υ) +
            ∫ υ in (1 : ℝ)..(1 / ε), Nfun υ := by
    have h01' := integral_add_adjacent_intervals hNleft hNhalf
    have h12' := integral_add_adjacent_intervals (hNleft.trans hNhalf) hN1
    linarith
  linarith [hMsplit, hNglue, hleft, hhalf, htail]

/-! ## Window `I` and error `E₁` -/

theorem k_of_sq {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    k (1 - y ^ 2) = 1 / (y * (1 + y)) := by
  have hs0 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.le, hy1, sq_nonneg y]
  have hs1 : 1 - y ^ 2 < 1 := by nlinarith [sq_pos_of_pos hy]
  have hyy : √(1 - (1 - y ^ 2)) = y := by
    simp only [sub_sub_cancel]
    exact sqrt_sq hy.le
  simp only [k, hyy]
  have hyne : y ≠ 0 := ne_of_gt hy
  field_simp [hyne]
  ring

theorem I_jacobi {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hys : √(1 - ε) * s ≤ 1) :
    let b := √(1 - ε)
    (k (1 - (b * s) ^ 2) * ((1 - (b * s) ^ 2) - ε) ^ (-((5 : ℝ) / 6))) *
        (2 * (b * s) * b) =
      2 * (1 - ε) ^ (-((1 : ℝ) / 3)) * PhiIntegrand b s := by
  intro b
  have hb0 : 0 < b := sqrt_pos.mpr (by linarith)
  have hy : 0 < b * s := mul_pos hb0 hs0
  have hy1 : b * s ≤ 1 := by simpa [b] using hys
  have hb2 : b ^ 2 = 1 - ε := sq_sqrt (by linarith)
  have hbsne : b * s ≠ 0 := ne_of_gt hy
  have hbne : b ≠ 0 := ne_of_gt hb0
  have hden : 1 + b * s ≠ 0 := by nlinarith [hb0.le, hs0.le]
  have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs0.le, hs1, sq_nonneg s]
  have hpow : b * (1 - ε) ^ (-((5 : ℝ) / 6)) = (1 - ε) ^ (-((1 : ℝ) / 3)) := by
    have hbpow : b = (1 - ε) ^ ((1 : ℝ) / 2) := sqrt_eq_rpow (1 - ε)
    rw [hbpow, ← Real.rpow_add (by linarith)]
    congr 1
    ring
  have harg : 1 - (b * s) ^ 2 - ε = (1 - ε) * (1 - s ^ 2) := by
    have : (b * s) ^ 2 = b ^ 2 * s ^ 2 := by ring
    rw [this, hb2]; ring
  rw [k_of_sq hy hy1, harg,
    Real.mul_rpow (by linarith : (0 : ℝ) ≤ 1 - ε) hnn]
  calc
    (1 / (b * s * (1 + b * s))) *
          ((1 - ε) ^ (-((5 : ℝ) / 6)) * (1 - s ^ 2) ^ (-((5 : ℝ) / 6))) *
        (2 * (b * s) * b)
        = 2 * (b * (1 - ε) ^ (-((5 : ℝ) / 6))) *
            ((1 - s ^ 2) ^ (-((5 : ℝ) / 6)) / (1 + b * s)) := by
          field_simp [hbsne, hden, hbne]
          try ring
    _ = 2 * (1 - ε) ^ (-((1 : ℝ) / 3)) *
            ((1 - s ^ 2) ^ (-((5 : ℝ) / 6)) / (1 + b * s)) := by
          rw [hpow]
    _ = 2 * (1 - ε) ^ (-((1 : ℝ) / 3)) * PhiIntegrand b s := by
          simp only [PhiIntegrand, m0Fun]
          try ring

theorem intervalIntegrable_Phi {b : ℝ} (hb0 : 0 ≤ b) :
    IntervalIntegrable (PhiIntegrand b) volume 0 1 := by
  have hW : ContinuousOn (fun s : ℝ => (1 + b * s)⁻¹) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro s hs
    nlinarith [hb0, hs.1]
  have := intervalIntegrable_m0.mul_continuousOn hW
  simpa [PhiIntegrand, div_eq_mul_inv] using this

theorem PhiIntegrand_nonneg {b s : ℝ} (hb0 : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ PhiIntegrand b s :=
  div_nonneg (Real.rpow_nonneg (by nlinarith [sq_nonneg s, hs0, hs1]) _)
    (by nlinarith [hb0, hs0])

set_option maxHeartbeats 800000 in
theorem I_window_le {ε θ η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (hθ : 0 < θ) (hη : 0 < η) (_hη1 : η ≤ 1 / 2)
    (hfit : ε * (1 + θ) + η < 1) :
    (∫ ω in (ε * (1 + θ))..(1 - η), k ω * (ω - ε) ^ (-((5 : ℝ) / 6))) ≤
      2 * ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) * (226 : ℝ) / 100 := by
  have hc : (4 : ℝ) / 5 ≤ 1 - ε := by linarith
  have hc1 : 1 - ε ≤ 1 := by linarith
  have hδη : ε * (1 + θ) ≤ 1 - η := by linarith
  set b := √(1 - ε)
  have hb0 : 0 < b := sqrt_pos.mpr (by linarith)
  have hct : 0 < 1 - ε - ε * θ := by linarith
  have hyle : √η ≤ √(1 - ε - ε * θ) := Real.sqrt_le_sqrt (by linarith)
  have hsmin : 0 ≤ √η / b := div_nonneg (sqrt_nonneg _) hb0.le
  have hsmax : √(1 - ε - ε * θ) / b ≤ 1 := by
    have hle : √(1 - ε - ε * θ) ≤ b :=
      Real.sqrt_le_sqrt (by nlinarith [hε0.le, hθ.le])
    exact (div_le_one hb0).mpr hle
  have hss : √η / b ≤ √(1 - ε - ε * θ) / b :=
    div_le_div_of_nonneg_right hyle hb0.le
  have hf : ∀ s ∈ uIcc (√η / b) (√(1 - ε - ε * θ) / b),
      HasDerivAt (fun t : ℝ => 1 - (b * t) ^ 2)
        (-((2 : ℝ) * (b * s) ^ (1 : ℕ) * b)) s := by
    intro s _
    simpa using (((hasDerivAt_id s).const_mul b).pow 2).const_sub (1 : ℝ)
  have hf' : ContinuousOn (fun s : ℝ => -((2 : ℝ) * (b * s) ^ (1 : ℕ) * b))
      (uIcc (√η / b) (√(1 - ε - ε * θ) / b)) := by fun_prop
  have him : (fun t : ℝ => 1 - (b * t) ^ 2) ''
      uIcc (√η / b) (√(1 - ε - ε * θ) / b) ⊆ uIcc (ε * (1 + θ)) (1 - η) := by
    rw [uIcc_of_le hss, uIcc_of_le hδη]
    intro ω hω
    rcases hω with ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := le_trans hsmin hs.1
    constructor
    · have : (b * s) ^ 2 ≤ 1 - ε - ε * θ := by
        have hle : b * s ≤ √(1 - ε - ε * θ) := by
          have : s ≤ √(1 - ε - ε * θ) / b := hs.2
          rw [le_div_iff₀ hb0, mul_comm] at this
          exact this
        have := (sq_le_sq₀ (mul_nonneg hb0.le hs0) (sqrt_nonneg _)).mpr hle
        rwa [sq_sqrt (le_of_lt hct)] at this
      have hleω : ε * (1 + θ) ≤ 1 - (b * s) ^ 2 := by
        have hring : 1 - (1 - ε - ε * θ) = ε * (1 + θ) := by ring
        linarith [this, hring]
      exact hleω
    · have : η ≤ (b * s) ^ 2 := by
        have hge : √η ≤ b * s := by
          have : √η / b ≤ s := hs.1
          rw [div_le_iff₀ hb0, mul_comm] at this
          exact this
        have := (sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg hb0.le hs0)).mpr hge
        rwa [sq_sqrt hη.le] at this
      have hgeω : 1 - (b * s) ^ 2 ≤ 1 - η := by linarith [this]
      exact hgeω
  have hg : ContinuousOn (fun ω : ℝ => k ω * (ω - ε) ^ (-((5 : ℝ) / 6)))
      ((fun t : ℝ => 1 - (b * t) ^ 2) ''
        uIcc (√η / b) (√(1 - ε - ε * θ) / b)) := by
    have hcont : ContinuousOn (fun ω : ℝ => k ω * (ω - ε) ^ (-((5 : ℝ) / 6)))
        (uIcc (ε * (1 + θ)) (1 - η)) := by
      rw [uIcc_of_le hδη]
      apply ContinuousOn.mul
      · unfold k
        apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro ω hω
        have : 0 < √(1 - ω) := sqrt_pos.mpr (by linarith [hω.2])
        positivity
      · exact ContinuousOn.rpow_const (by fun_prop) fun ω hω =>
          Or.inl (by nlinarith [hω.1, hε0, hθ])
    exact hcont.mono him
  have hcomp :=
    intervalIntegral.integral_comp_mul_deriv' (f := fun t : ℝ => 1 - (b * t) ^ 2)
      (f' := fun s : ℝ => -((2 : ℝ) * (b * s) ^ (1 : ℕ) * b))
      (g := fun ω : ℝ => k ω * (ω - ε) ^ (-((5 : ℝ) / 6))) hf hf' hg
  have hjac : ∀ s ∈ uIcc (√η / b) (√(1 - ε - ε * θ) / b),
      (k (1 - (b * s) ^ 2) * ((1 - (b * s) ^ 2) - ε) ^ (-((5 : ℝ) / 6))) *
          (2 * (b * s) * b) =
        2 * (1 - ε) ^ (-((1 : ℝ) / 3)) * PhiIntegrand b s := by
    intro s hs
    rw [uIcc_of_le hss] at hs
    have hspos : 0 < s := lt_of_lt_of_le (div_pos (sqrt_pos.mpr hη) hb0) hs.1
    have hsle : s ≤ 1 := le_trans hs.2 hsmax
    have hys : b * s ≤ 1 := by
      have : s ≤ √(1 - ε - ε * θ) / b := hs.2
      have hle : b * s ≤ √(1 - ε - ε * θ) := by
        rw [le_div_iff₀ hb0, mul_comm] at this
        exact this
      exact le_trans hle (le_of_lt ((sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
        (by nlinarith [hε0.le, hθ.le, hε])))
    simpa [b] using I_jacobi hε0 (by linarith) hspos hsle (by simpa [b] using hys)
  have hcongr : ∀ s ∈ uIcc (√η / b) (√(1 - ε - ε * θ) / b),
      (k (1 - (b * s) ^ 2) * ((1 - (b * s) ^ 2) - ε) ^ (-((5 : ℝ) / 6))) *
          (-((2 : ℝ) * (b * s) ^ (1 : ℕ) * b)) =
        -(2 * (1 - ε) ^ (-((1 : ℝ) / 3)) * PhiIntegrand b s) := by
    intro s hs
    have hpow : (2 : ℝ) * (b * s) ^ (1 : ℕ) * b = 2 * (b * s) * b := by simp [pow_one]
    have := hjac s hs
    linarith
  have hfmin : 1 - (b * (√η / b)) ^ 2 = 1 - η := by
    have : b * (√η / b) = √η := mul_div_cancel₀ _ (ne_of_gt hb0)
    rw [this, sq_sqrt hη.le]
  have hfmax : 1 - (b * (√(1 - ε - ε * θ) / b)) ^ 2 = ε * (1 + θ) := by
    have : b * (√(1 - ε - ε * θ) / b) = √(1 - ε - ε * θ) :=
      mul_div_cancel₀ _ (ne_of_gt hb0)
    rw [this, sq_sqrt (le_of_lt hct)]
    ring
  have hcomp' :
      (∫ s in (√η / b)..(√(1 - ε - ε * θ) / b),
          (k (1 - (b * s) ^ 2) * ((1 - (b * s) ^ 2) - ε) ^ (-((5 : ℝ) / 6))) *
            (-((2 : ℝ) * (b * s) ^ (1 : ℕ) * b))) =
        ∫ ω in (1 - η)..(ε * (1 + θ)),
          k ω * (ω - ε) ^ (-((5 : ℝ) / 6)) := by
    simpa [hfmin, hfmax] using hcomp
  have hIneg :
      (∫ ω in (1 - η)..(ε * (1 + θ)), k ω * (ω - ε) ^ (-((5 : ℝ) / 6))) =
        -∫ ω in (ε * (1 + θ))..(1 - η), k ω * (ω - ε) ^ (-((5 : ℝ) / 6)) :=
    intervalIntegral.integral_symm _ _
  have hrew :
      (∫ s in (√η / b)..(√(1 - ε - ε * θ) / b),
          (k (1 - (b * s) ^ 2) * ((1 - (b * s) ^ 2) - ε) ^ (-((5 : ℝ) / 6))) *
            (-((2 : ℝ) * (b * s) ^ (1 : ℕ) * b))) =
        -((2 * (1 - ε) ^ (-((1 : ℝ) / 3))) *
          ∫ s in (√η / b)..(√(1 - ε - ε * θ) / b), PhiIntegrand b s) := by
    have hmul :
        (∫ s in (√η / b)..(√(1 - ε - ε * θ) / b),
            -(2 * (1 - ε) ^ (-((1 : ℝ) / 3)) * PhiIntegrand b s)) =
          -((2 * (1 - ε) ^ (-((1 : ℝ) / 3))) *
            ∫ s in (√η / b)..(√(1 - ε - ε * θ) / b), PhiIntegrand b s) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [← hmul]
    exact intervalIntegral.integral_congr hcongr
  have hIeq :
      (∫ ω in (ε * (1 + θ))..(1 - η), k ω * (ω - ε) ^ (-((5 : ℝ) / 6))) =
        (2 * (1 - ε) ^ (-((1 : ℝ) / 3))) *
          ∫ s in (√η / b)..(√(1 - ε - ε * θ) / b), PhiIntegrand b s := by
    linarith [hcomp', hIneg, hrew]
  have hΦwin :
      (∫ s in (√η / b)..(√(1 - ε - ε * θ) / b), PhiIntegrand b s) ≤
        ∫ s in (0 : ℝ)..1, PhiIntegrand b s := by
    have hΦ := intervalIntegrable_Phi hb0.le
    have h0 : IntervalIntegrable (PhiIntegrand b) volume 0 (√η / b) :=
      hΦ.mono (by
        rw [uIcc_of_le hsmin, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc le_rfl (le_trans hss hsmax)) le_rfl
    have h1 : IntervalIntegrable (PhiIntegrand b) volume (√η / b)
        (√(1 - ε - ε * θ) / b) :=
      hΦ.mono (by
        rw [uIcc_of_le hss, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc hsmin hsmax) le_rfl
    have h2 : IntervalIntegrable (PhiIntegrand b)
        volume (√(1 - ε - ε * θ) / b) 1 :=
      hΦ.mono (by
        rw [uIcc_of_le hsmax, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Icc_subset_Icc (le_trans hsmin hss) le_rfl) le_rfl
    have hadd := integral_add_adjacent_intervals h0 h1
    have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
    have n0 : 0 ≤ ∫ s in (0 : ℝ)..(√η / b), PhiIntegrand b s :=
      intervalIntegral.integral_nonneg hsmin fun s hs =>
        PhiIntegrand_nonneg hb0.le hs.1 (le_trans hs.2 (le_trans hss hsmax))
    have n2 : 0 ≤ ∫ s in (√(1 - ε - ε * θ) / b)..1, PhiIntegrand b s :=
      intervalIntegral.integral_nonneg hsmax fun s hs =>
        PhiIntegrand_nonneg hb0.le (le_trans hsmin (le_trans hss hs.1)) hs.2
    linarith [hadd, hadd']
  have hΦ := Phi_le_num hc hc1
  have hcbrt : (1 - ε) ^ (-((1 : ℝ) / 3)) ≤ ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by linarith) hc (by norm_num)
  have hnnΦ : 0 ≤ ∫ s in (0 : ℝ)..1, PhiIntegrand b s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
      PhiIntegrand_nonneg hb0.le hs.1 hs.2
  have hnnc : 0 ≤ (1 - ε) ^ (-((1 : ℝ) / 3)) :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  have : (2 * (1 - ε) ^ (-((1 : ℝ) / 3))) *
        ∫ s in (√η / b)..(√(1 - ε - ε * θ) / b), PhiIntegrand b s ≤
      2 * ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) * (226 : ℝ) / 100 := by
    nlinarith [hΦwin, hΦ, hcbrt, hnnΦ, hnnc]
  linarith [hIeq, this]

/-! ## Near-one remainder of `E₁` -/

theorem integral_absN_near_one {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ|) ≤
      (3 / 2) * θ ^ ((2 : ℝ) / 3) + θ := by
  have hab : (1 : ℝ) ≤ 1 + θ := by linarith
  have hθ2 : 1 + θ ≤ 2 := by linarith
  have hf := intervalIntegrable_N_from_one hab
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 (1 + θ) :=
    intervalIntegrable_const
  have hbnd := (intervalIntegrable_sub_one_neg_third hab).add hconst
  have hmono :
      (∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ|) ≤
        ∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3) + 1 := by
    refine intervalIntegral.integral_mono_on hab hf.abs hbnd fun υ hυ => ?_
    rcases eq_or_lt_of_le hυ.1 with h1 | h1
    · subst h1
      have hN : |Nfun 1| = 1 := by
        have h1p : (1 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := Real.one_rpow _
        have h2p : (1 : ℝ) ^ (-((1 : ℝ) / 3)) = 1 := Real.one_rpow _
        have h0p : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
        simp only [Nfun, sub_self, abs_zero, h1p, h2p, h0p, sub_zero, mul_one, abs_one]
      have hr : ((1 : ℝ) - 1) ^ (-(1 : ℝ) / 3) = 0 := by
        simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0)]
      linarith
    · have hle := absN_le_sub_one_neg_third h1 (le_trans hυ.2 hθ2)
      have : 0 ≤ (υ - 1) ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
      linarith [hle]
  have hsplit :
      (∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3) + 1) =
        (∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3)) +
          ∫ υ in (1 : ℝ)..(1 + θ), (1 : ℝ) :=
    intervalIntegral.integral_add (intervalIntegrable_sub_one_neg_third hab) hconst
  have hcomp :=
    intervalIntegral.integral_comp_sub_right (d := (1 : ℝ))
      (f := fun u : ℝ => u ^ (-(1 : ℝ) / 3)) (a := (1 : ℝ)) (b := 1 + θ)
  have hr := integral_rpow (r := -(1 : ℝ) / 3) (a := (0 : ℝ)) (b := θ)
    (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
  have hz : (0 : ℝ) ^ (-(1 : ℝ) / 3 + 1) = 0 := by
    have : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
  have hinter : (∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3)) =
      (3 / 2) * θ ^ ((2 : ℝ) / 3) := by
    have h0 : (1 : ℝ) - 1 = 0 := by ring
    have h1 : (1 + θ) - 1 = θ := by ring
    rw [hcomp, h0, h1, hr, hz, hden]
    have hne : (2 : ℝ) ≠ 0 := by norm_num
    field_simp
    ring
  have hone : (∫ υ in (1 : ℝ)..(1 + θ), (1 : ℝ)) = θ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith [hmono, hsplit, hinter, hone]

theorem eps_le_c_eps56 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    ε ≤ (10 : ℝ) / 13 * ε ^ ((5 : ℝ) / 6) := by
  have : ε = ε ^ ((1 : ℝ) / 6) * ε ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hε0]; norm_num
  have hep : ε ^ ((1 : ℝ) / 6) ≤ (10 : ℝ) / 13 :=
    le_trans (Real.rpow_le_rpow hε0.le hε (by norm_num)) fifth_pow_sixth_le
  nlinarith [Real.rpow_nonneg hε0.le ((5 : ℝ) / 6), hep]

set_option maxHeartbeats 800000 in
theorem Eone_near_le {ε θ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    (∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| * (Mweight ε υ - 1)) ≤
      10 * ε ^ ((5 : ℝ) / 6) * θ ^ ((2 : ℝ) / 3) := by
  have hab : (1 : ℝ) ≤ 1 + θ := by linarith
  have hs : ε * (1 + θ) ≤ 1 / 2 := by nlinarith
  have hw := Mweight_sub_one_le hε0 (by linarith : (0 : ℝ) ≤ 1 + θ) hs
  have hN := intervalIntegrable_N_from_one hab
  have hW : ContinuousOn (fun υ : ℝ => Mweight ε υ - 1) (uIcc (1 : ℝ) (1 + θ)) :=
    (cont_Mweight hε0 (by norm_num) (by nlinarith) hab).sub continuousOn_const
  have hf := hN.abs.mul_continuousOn hW
  have hmono :
      (∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| * (Mweight ε υ - 1)) ≤
        (Mweight ε (1 + θ) - 1) * ∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| := by
    have hg := hN.abs.const_mul (Mweight ε (1 + θ) - 1)
    have hle :=
      intervalIntegral.integral_mono_on hab hf hg fun υ hυ => by
        have hnn : 0 ≤ |Nfun υ| := abs_nonneg _
        have hwmono : Mweight ε υ - 1 ≤ Mweight ε (1 + θ) - 1 := by
          have hle' : 1 - ε * (1 + θ) ≤ 1 - ε * υ := by nlinarith [hε0.le, hυ.1, hυ.2]
          have hpos : 0 < 1 - ε * (1 + θ) := by nlinarith
          have : (1 - ε * υ) ^ (-((1 : ℝ) / 2)) ≤
              (1 - ε * (1 + θ)) ^ (-((1 : ℝ) / 2)) :=
            Real.rpow_le_rpow_of_exponent_nonpos hpos hle' (by norm_num)
          simp only [Mweight]; linarith
        have := mul_le_mul_of_nonneg_left hwmono hnn
        simpa [mul_comm (Mweight ε (1 + θ) - 1)] using this
    have hmul :
        (∫ υ in (1 : ℝ)..(1 + θ), (Mweight ε (1 + θ) - 1) * |Nfun υ|) =
          (Mweight ε (1 + θ) - 1) * ∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| :=
      intervalIntegral.integral_const_mul _ _
    exact hle.trans_eq hmul
  have hNbd := integral_absN_near_one hθ (le_trans hθ1 (by norm_num))
  have hwbd : Mweight ε (1 + θ) - 1 ≤ √2 * ε * (1 + θ) := by
    simpa [mul_assoc] using hw
  have hθ23 : θ ≤ θ ^ ((2 : ℝ) / 3) := by
    have : θ ^ (1 : ℝ) ≤ θ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hθ (by linarith : θ ≤ 1)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
    simpa [Real.rpow_one] using this
  have hθnn := Real.rpow_nonneg hθ.le ((2 : ℝ) / 3)
  have hsum : (3 / 2) * θ ^ ((2 : ℝ) / 3) + θ ≤ (5 / 2) * θ ^ ((2 : ℝ) / 3) := by
    nlinarith [hθ23, hθnn]
  have hεpow := eps_le_c_eps56 hε0 hε
  have h1θ : (1 : ℝ) + θ ≤ 3 / 2 := by linarith
  have hεnn := Real.rpow_nonneg hε0.le ((5 : ℝ) / 6)
  have hsqrt2 : √(2 : ℝ) ≤ 2 := by
    have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
    have h4 : √(4 : ℝ) = 2 := sqrt_four
    rwa [h4] at this
  have hNnn : 0 ≤ ∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| :=
    intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  have hw0 : 0 ≤ Mweight ε (1 + θ) - 1 := by
    have : (1 : ℝ) ≤ Mweight ε (1 + θ) :=
      Mweight_ge_one hε0 (by linarith) (by nlinarith)
    linarith
  have hprod :
      √2 * (1 + θ) * ((3 / 2) * θ ^ ((2 : ℝ) / 3) + θ) * ε ≤
        10 * ε ^ ((5 : ℝ) / 6) * θ ^ ((2 : ℝ) / 3) := by
    have hL : √2 * (1 + θ) ≤ 2 * (3 / 2) := by nlinarith [hsqrt2, h1θ]
    have hM : √2 * (1 + θ) * ((3 / 2) * θ ^ ((2 : ℝ) / 3) + θ) ≤
        3 * ((5 / 2) * θ ^ ((2 : ℝ) / 3)) := by
      have hLnn : 0 ≤ √2 * (1 + θ) := mul_nonneg (sqrt_nonneg _) (by linarith)
      nlinarith [hL, hsum, hθnn, hLnn]
    have hR : 3 * (5 / 2) * (10 / 13) ≤ 10 := by norm_num
    have hMnn : 0 ≤ √2 * (1 + θ) * ((3 / 2) * θ ^ ((2 : ℝ) / 3) + θ) := by
      nlinarith [sqrt_nonneg (2 : ℝ), hθ.le, hθnn]
    nlinarith [hM, hεpow, hθnn, hεnn, hMnn, hR]
  have hwbd' : Mweight ε (1 + θ) - 1 ≤ √2 * (1 + θ) * ε := by
    convert hwbd using 1; ring
  calc
    (∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| * (Mweight ε υ - 1))
        ≤ (Mweight ε (1 + θ) - 1) * ∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| := hmono
    _ ≤ (√2 * (1 + θ) * ε) * ((3 / 2) * θ ^ ((2 : ℝ) / 3) + θ) :=
        mul_le_mul hwbd' hNbd hNnn
          (mul_nonneg (mul_nonneg (sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 1 + θ))
            hε0.le)
    _ = √2 * (1 + θ) * ((3 / 2) * θ ^ ((2 : ℝ) / 3) + θ) * ε := by ring
    _ ≤ 10 * ε ^ ((5 : ℝ) / 6) * θ ^ ((2 : ℝ) / 3) := hprod

/-! ## Far-tail remainder near `1/ε` -/

theorem two_rpow_eleven_sixths_le : (2 : ℝ) ^ ((11 : ℝ) / 6) ≤ 4 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hexp : (1 : ℝ) + (5 : ℝ) / 6 = (11 : ℝ) / 6 := by ring
  rw [← hexp, Real.rpow_add h2, Real.rpow_one]
  nlinarith [two_rpow_five_sixths_le_two]

set_option maxHeartbeats 800000 in
theorem Eone_far_le {ε η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    (∫ υ in ((1 - η) / ε)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1)) ≤
      16 * ε ^ ((5 : ℝ) / 6) * √η := by
  have ha : (1 - η) / ε ≤ 1 / ε :=
    div_le_div_of_nonneg_right (by linarith) hε0.le
  have ha2 : (2 : ℝ) ≤ (1 - η) / ε := by
    have : (2 : ℝ) * ε ≤ 1 - η := by nlinarith [hε, hη1]
    exact (le_div_iff₀ hε0).mpr this
  have hmid : 1 / (2 * ε) ≤ (1 - η) / ε := by
    have hhalf : (1 : ℝ) / 2 ≤ 1 - η := by linarith
    have : ((1 : ℝ) / 2) / ε ≤ (1 - η) / ε :=
      div_le_div_of_nonneg_right hhalf hε0.le
    have heq : (1 : ℝ) / (2 * ε) = ((1 : ℝ) / 2) / ε := by field_simp
    rwa [heq]
  have hab_tail : 1 / (2 * ε) ≤ 1 / ε :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hNtail : IntervalIntegrable
      (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1)) volume ((1 - η) / ε) (1 / ε) :=
    (intervalIntegrable_Eone_tail hε0 hε).mono (by
      rw [uIcc_of_le ha, uIcc_of_le hab_tail]
      exact Icc_subset_Icc hmid le_rfl) le_rfl
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 (η / ε) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hbound : IntervalIntegrable
      (fun υ : ℝ =>
        2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
          (1 / ε - υ) ^ (-((1 : ℝ) / 2)))
      volume ((1 - η) / ε) (1 / ε) := by
    have h' := (hr.const_mul
        (2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)))).comp_sub_left
      (1 / ε)
    have e1 : 1 / ε - (0 : ℝ) = 1 / ε := sub_zero _
    have e2 : 1 / ε - η / ε = (1 - η) / ε := div_sub_div_same _ _ _
    rw [e1, e2] at h'
    exact h'.symm
  have hmono :
      (∫ υ in ((1 - η) / ε)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1)) ≤
        ∫ υ in ((1 - η) / ε)..(1 / ε),
          2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
            (1 / ε - υ) ^ (-((1 : ℝ) / 2)) := by
    refine intervalIntegral.integral_mono_on ha hNtail hbound fun υ hυ => ?_
    have hυ2 : (2 : ℝ) ≤ υ := le_trans ha2 hυ.1
    have hNle := absN_le hυ2
    have hnn : 0 ≤ |Nfun υ| := abs_nonneg _
    have hw1 : |Nfun υ| * (Mweight ε υ - 1) ≤ |Nfun υ| * Mweight ε υ := by
      nlinarith [hnn]
    have hM : Mweight ε υ =
        ε ^ (-((1 : ℝ) / 2)) * (1 / ε - υ) ^ (-((1 : ℝ) / 2)) := by
      have heq : 1 - ε * υ = ε * (1 / ε - υ) := by field_simp; try ring
      have hnn' : 0 ≤ 1 / ε - υ := sub_nonneg.mpr hυ.2
      simp only [Mweight, heq]
      rw [Real.mul_rpow hε0.le hnn']
    have hp : υ ^ (-((11 : ℝ) / 6)) ≤ ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < (1 - η) / ε)
        hυ.1 (by norm_num)
    have h1 : |Nfun υ| ≤ 2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) :=
      le_trans hNle (mul_le_mul_of_nonneg_left hp (by norm_num))
    have h2nn : 0 ≤ ε ^ (-((1 : ℝ) / 2)) * (1 / ε - υ) ^ (-((1 : ℝ) / 2)) :=
      mul_nonneg (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg (sub_nonneg.mpr hυ.2) _)
    have hprod : |Nfun υ| * Mweight ε υ ≤
        2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
          (1 / ε - υ) ^ (-((1 : ℝ) / 2)) := by
      rw [hM]
      nlinarith [h1, h2nn]
    exact le_trans hw1 hprod
  have hinter :
      (∫ υ in ((1 - η) / ε)..(1 / ε),
          2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
            (1 / ε - υ) ^ (-((1 : ℝ) / 2))) =
        2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
          ∫ t in (0 : ℝ)..(η / ε), t ^ (-((1 : ℝ) / 2)) := by
    have hCm :
        (∫ υ in ((1 - η) / ε)..(1 / ε),
            2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
              (1 / ε - υ) ^ (-((1 : ℝ) / 2))) =
          2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
            ∫ υ in ((1 - η) / ε)..(1 / ε), (1 / ε - υ) ^ (-((1 : ℝ) / 2)) :=
      intervalIntegral.integral_const_mul _ _
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => t ^ (-((1 : ℝ) / 2))) (d := 1 / ε)
      (a := (1 - η) / ε) (b := 1 / ε)
    have e1 : 1 / ε - 1 / ε = (0 : ℝ) := sub_self _
    have e2 : 1 / ε - (1 - η) / ε = η / ε := by
      have : 1 / ε - (1 - η) / ε = (1 - (1 - η)) / ε := div_sub_div_same _ _ _
      rwa [sub_sub_cancel] at this
    rw [hCm, hcomp, e1, e2]
  have hrpow := integral_rpow (r := -((1 : ℝ) / 2)) (a := (0 : ℝ)) (b := η / ε)
    (Or.inl (by norm_num : (-1 : ℝ) < -((1 : ℝ) / 2)))
  have hz : (0 : ℝ) ^ (-((1 : ℝ) / 2) + 1) = 0 := by
    have : -((1 : ℝ) / 2) + 1 = (1 : ℝ) / 2 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -((1 : ℝ) / 2) + 1 = (1 : ℝ) / 2 := by ring
  have hval : (∫ t in (0 : ℝ)..(η / ε), t ^ (-((1 : ℝ) / 2))) =
      2 * √(η / ε) := by
    have hsqrt : √(η / ε) = (η / ε) ^ ((1 : ℝ) / 2) := sqrt_eq_rpow _
    rw [hrpow, hz, hden, sub_zero, hsqrt]
    have hne : ((1 : ℝ) / 2) ≠ 0 := by norm_num
    field_simp [hne]
    ring
  have hpow : ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) ≤ (2 * ε) ^ ((11 : ℝ) / 6) := by
    have : ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) ≤
        (1 / (2 * ε)) ^ (-((11 : ℝ) / 6)) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by positivity) hmid (by norm_num)
    have hpos : (0 : ℝ) ≤ 2 * ε := by positivity
    have hinv : (1 / (2 * ε)) ^ (-((11 : ℝ) / 6)) = (2 * ε) ^ ((11 : ℝ) / 6) := by
      rw [one_div, Real.inv_rpow hpos, Real.rpow_neg hpos, inv_inv]
    rwa [hinv] at this
  have hscale :
      2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
          (2 * √(η / ε)) ≤
        16 * ε ^ ((5 : ℝ) / 6) * √η := by
    have hsqrt : √(η / ε) = √η / √ε := Real.sqrt_div hη.le ε
    have hrε : ε ^ (-((1 : ℝ) / 2)) = (√ε)⁻¹ := by
      rw [sqrt_eq_rpow, Real.rpow_neg hε0.le]
    have h2ε : (2 * ε) ^ ((11 : ℝ) / 6) =
        2 ^ ((11 : ℝ) / 6) * ε ^ ((11 : ℝ) / 6) :=
      Real.mul_rpow (by norm_num) hε0.le
    have hεs : 0 < √ε := sqrt_pos.mpr hε0
    have hexp : ε ^ ((11 : ℝ) / 6) * (√ε)⁻¹ * (√ε)⁻¹ = ε ^ ((5 : ℝ) / 6) := by
      have hassoc : ε ^ ((11 : ℝ) / 6) * (√ε)⁻¹ * (√ε)⁻¹ =
          ε ^ ((11 : ℝ) / 6) * ((√ε)⁻¹ * (√ε)⁻¹) := by ring
      have hsq : (√ε)⁻¹ * (√ε)⁻¹ = ε⁻¹ := by
        have hne := (sqrt_pos.mpr hε0).ne'
        field_simp [hne]
      rw [hassoc, hsq, ← Real.rpow_neg_one ε, ← Real.rpow_add hε0]
      ring_nf
    have hmaj :
        2 * (2 * ε) ^ ((11 : ℝ) / 6) * ε ^ (-((1 : ℝ) / 2)) * (2 * √(η / ε)) ≤
          16 * ε ^ ((5 : ℝ) / 6) * √η := by
      rw [h2ε, hsqrt, hrε]
      have hrew :
          2 * (2 ^ ((11 : ℝ) / 6) * ε ^ ((11 : ℝ) / 6)) * (√ε)⁻¹ *
              (2 * (√η / √ε)) =
            4 * 2 ^ ((11 : ℝ) / 6) *
              (ε ^ ((11 : ℝ) / 6) * (√ε)⁻¹ * (√ε)⁻¹) * √η := by
        have : √η / √ε = √η * (√ε)⁻¹ := div_eq_mul_inv _ _
        rw [this]
        ring
      rw [hrew, hexp]
      have hC : 4 * (2 : ℝ) ^ ((11 : ℝ) / 6) ≤ 16 := by
        nlinarith [two_rpow_eleven_sixths_le]
      have hnn : 0 ≤ ε ^ ((5 : ℝ) / 6) * √η :=
        mul_nonneg (Real.rpow_nonneg hε0.le _) (sqrt_nonneg _)
      have : 4 * (2 : ℝ) ^ ((11 : ℝ) / 6) * (ε ^ ((5 : ℝ) / 6) * √η) ≤
          16 * (ε ^ ((5 : ℝ) / 6) * √η) :=
        mul_le_mul_of_nonneg_right hC hnn
      convert this using 1 <;> ring
    have hnn1 : 0 ≤ ε ^ (-((1 : ℝ) / 2)) := Real.rpow_nonneg hε0.le _
    have hnn2 : 0 ≤ ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) :=
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (1 - η) / ε) _).le
    have hnn3 : 0 ≤ √(η / ε) := sqrt_nonneg _
    have hcmp :
        2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
            (2 * √(η / ε)) ≤
          2 * (2 * ε) ^ ((11 : ℝ) / 6) * ε ^ (-((1 : ℝ) / 2)) *
            (2 * √(η / ε)) := by
      have h2C : 0 ≤ 2 * √(η / ε) := mul_nonneg (by norm_num) hnn3
      have h2A : (2 : ℝ) * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) ≤
          2 * (2 * ε) ^ ((11 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      have h2AB :
          (2 : ℝ) * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) ≤
            2 * (2 * ε) ^ ((11 : ℝ) / 6) * ε ^ (-((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right h2A hnn1
      exact mul_le_mul_of_nonneg_right h2AB h2C
    exact le_trans hcmp hmaj
  calc
    (∫ υ in ((1 - η) / ε)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1))
        ≤ ∫ υ in ((1 - η) / ε)..(1 / ε),
            2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
              (1 / ε - υ) ^ (-((1 : ℝ) / 2)) := hmono
    _ = 2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
          ∫ t in (0 : ℝ)..(η / ε), t ^ (-((1 : ℝ) / 2)) := hinter
    _ = 2 * ((1 - η) / ε) ^ (-((11 : ℝ) / 6)) * ε ^ (-((1 : ℝ) / 2)) *
          (2 * √(η / ε)) := by rw [hval]
    _ ≤ 16 * ε ^ ((5 : ℝ) / 6) * √η := hscale

/-! ## Window via Lemma ψ + `ω = ε υ` -/

noncomputable def Iintegrand (ε ω : ℝ) : ℝ :=
  k ω * (ω - ε) ^ (-((5 : ℝ) / 6))

theorem window_rpow {ε υ : ℝ} (hε0 : 0 < ε) (hυ : 1 < υ) :
    (υ - 1) ^ (-((5 : ℝ) / 6)) =
      ε ^ ((5 : ℝ) / 6) * (ε * υ - ε) ^ (-((5 : ℝ) / 6)) := by
  have hευ : 0 < ε * υ - ε := by nlinarith
  have heq : υ - 1 = (ε * υ - ε) / ε := by field_simp; try ring
  rw [heq, Real.div_rpow hευ.le hε0.le]
  have hr : ε ^ (-((5 : ℝ) / 6)) = (ε ^ ((5 : ℝ) / 6))⁻¹ :=
    Real.rpow_neg hε0.le _
  rw [hr, div_inv_eq_mul]
  ring

set_option maxHeartbeats 800000 in
theorem Eone_window_le {ε θ η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5)
    (hθ : 0 < θ) (hη : 0 < η) (_hη1 : η ≤ 1 / 2)
    (hfit : ε * (1 + θ) + η < 1) :
    (∫ υ in (1 + θ)..((1 - η) / ε), |Nfun υ| * (Mweight ε υ - 1)) ≤
      (ε ^ ((5 : ℝ) / 6) / 3) *
        ∫ ω in (ε * (1 + θ))..(1 - η), Iintegrand ε ω := by
  have habυ : 1 + θ ≤ (1 - η) / ε := by
    have : ε * (1 + θ) ≤ 1 - η := by linarith
    exact (le_div_iff₀ hε0).mpr (by linarith)
  have haω : ε * (1 + θ) ≤ 1 - η := by linarith
  have hεa : ε < ε * (1 + θ) := by nlinarith
  have hN : ContinuousOn (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
      (uIcc (1 + θ) ((1 - η) / ε)) := by
    apply ContinuousOn.mul
    · exact (cont_N_gt_one (by linarith : (1 : ℝ) < 1 + θ) habυ).abs
    · have hmul : ((1 - η) / ε) * ε = 1 - η := div_mul_cancel₀ _ (ne_of_gt hε0)
      have hb : ((1 - η) / ε) * ε < 1 := by rw [hmul]; linarith
      exact (cont_Mweight hε0 (by linarith : (0 : ℝ) ≤ 1 + θ) hb habυ).sub
        continuousOn_const
  have hf : IntervalIntegrable (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
      volume (1 + θ) ((1 - η) / ε) :=
    hN.intervalIntegrable
  have hg : IntervalIntegrable
      (fun υ : ℝ => (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6)))
      volume (1 + θ) ((1 - η) / ε) := by
    have hc : ContinuousOn
        (fun υ : ℝ => (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6)))
        (uIcc (1 + θ) ((1 - η) / ε)) := by
      rw [uIcc_of_le habυ]
      apply ContinuousOn.mul
      · apply ContinuousOn.mul continuousOn_const
        unfold k
        apply ContinuousOn.div continuousOn_const
        · refine ContinuousOn.add ?_ ?_
          · exact continuous_sqrt.comp_continuousOn
              (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          · exact (continuous_sqrt.comp_continuousOn
              (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).pow 2
        intro υ hυ
        have hmul : ε * υ ≤ 1 - η := by
          have : ε * ((1 - η) / ε) = 1 - η := mul_div_cancel₀ _ (ne_of_gt hε0)
          nlinarith [hυ.2, hε0.le]
        have : 0 < √(1 - ε * υ) := sqrt_pos.mpr (by linarith)
        positivity
      · exact ContinuousOn.rpow_const
          (continuousOn_id.sub continuousOn_const) fun υ hυ =>
          Or.inl (by linarith [hυ.1])
    exact hc.intervalIntegrable
  have hmono :
      (∫ υ in (1 + θ)..((1 - η) / ε), |Nfun υ| * (Mweight ε υ - 1)) ≤
        ∫ υ in (1 + θ)..((1 - η) / ε),
          (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6)) := by
    refine intervalIntegral.integral_mono_on habυ hf hg fun υ hυ => ?_
    have hυ1 : 1 < υ := lt_of_lt_of_le (by linarith : (1 : ℝ) < 1 + θ) hυ.1
    have hs0 : 0 ≤ ε * υ := mul_nonneg hε0.le (le_of_lt (lt_trans zero_lt_one hυ1))
    have hs1 : ε * υ < 1 := by
      have hmul : ε * υ ≤ ε * ((1 - η) / ε) :=
        mul_le_mul_of_nonneg_left hυ.2 hε0.le
      have heq : ε * ((1 - η) / ε) = 1 - η := mul_div_cancel₀ _ (ne_of_gt hε0)
      linarith
    have hw := Mweight_sub_one_eq hs0 hs1
    have hpsi := absN_eq_psi_div hυ1
    have hψ := lemma_psi hυ1
    have hυ0 : 0 < υ := lt_trans zero_lt_one hυ1
    have hk0 : 0 ≤ k (ε * υ) := by
      have hy : 0 < √(1 - ε * υ) := sqrt_pos.mpr (by linarith)
      simp only [k]
      positivity
    have hle : ε * psi υ * k (ε * υ) ≤
        ε * ((1 / 3) * (υ - 1) ^ (-((5 : ℝ) / 6))) * k (ε * υ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψ hε0.le) hk0
    calc
      |Nfun υ| * (Mweight ε υ - 1)
          = (psi υ / υ) * (ε * υ * k (ε * υ)) := by rw [hpsi, hw]
      _ = ε * psi υ * k (ε * υ) := by
            field_simp [ne_of_gt hυ0]; ring
      _ ≤ ε * ((1 / 3) * (υ - 1) ^ (-((5 : ℝ) / 6))) * k (ε * υ) := hle
      _ = (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6)) := by ring
  have hsubst :
      (∫ υ in (1 + θ)..((1 - η) / ε),
          (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6))) =
        (ε ^ ((5 : ℝ) / 6) / 3) *
          ∫ ω in (ε * (1 + θ))..(1 - η), Iintegrand ε ω := by
    have hcongr : ∀ υ ∈ uIcc (1 + θ) ((1 - η) / ε),
        (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6)) =
          (ε / 3) * ε ^ ((5 : ℝ) / 6) * Iintegrand ε (ε * υ) := by
      intro υ hυ
      rw [uIcc_of_le habυ] at hυ
      have hυ1 : 1 < υ := lt_of_lt_of_le (by linarith) hυ.1
      have hr := window_rpow hε0 hυ1
      simp only [Iintegrand]
      rw [hr]
      ring
    have hrew :
        (∫ υ in (1 + θ)..((1 - η) / ε),
            (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6))) =
          ∫ υ in (1 + θ)..((1 - η) / ε),
            (ε / 3) * ε ^ ((5 : ℝ) / 6) * Iintegrand ε (ε * υ) :=
      intervalIntegral.integral_congr hcongr
    have hmul :
        (∫ υ in (1 + θ)..((1 - η) / ε),
            ((ε / 3) * ε ^ ((5 : ℝ) / 6)) * Iintegrand ε (ε * υ)) =
          ((ε / 3) * ε ^ ((5 : ℝ) / 6)) *
            ∫ υ in (1 + θ)..((1 - η) / ε), Iintegrand ε (ε * υ) :=
      intervalIntegral.integral_const_mul _ _
    have hεb : ε * ((1 - η) / ε) = 1 - η := mul_div_cancel₀ _ (ne_of_gt hε0)
    have hcomp :
        (∫ υ in (1 + θ)..((1 - η) / ε), Iintegrand ε (ε * υ)) =
          ε⁻¹ * ∫ ω in (ε * (1 + θ))..(1 - η), Iintegrand ε ω := by
      have h := intervalIntegral.integral_comp_mul_left
        (f := Iintegrand ε) (c := ε) (ne_of_gt hε0)
        (a := 1 + θ) (b := (1 - η) / ε)
      simpa [hεb, smul_eq_mul] using h
    have hpow : (ε / 3) * ε ^ ((5 : ℝ) / 6) * ε⁻¹ =
        ε ^ ((5 : ℝ) / 6) / 3 := by
      have hne := ne_of_gt hε0
      field_simp [hne]
      ring
    calc
      (∫ υ in (1 + θ)..((1 - η) / ε),
          (ε / 3) * k (ε * υ) * (υ - 1) ^ (-((5 : ℝ) / 6)))
          = ∫ υ in (1 + θ)..((1 - η) / ε),
              (ε / 3) * ε ^ ((5 : ℝ) / 6) * Iintegrand ε (ε * υ) := hrew
      _ = ((ε / 3) * ε ^ ((5 : ℝ) / 6)) *
            ∫ υ in (1 + θ)..((1 - η) / ε), Iintegrand ε (ε * υ) := hmul
      _ = ((ε / 3) * ε ^ ((5 : ℝ) / 6)) *
            (ε⁻¹ * ∫ ω in (ε * (1 + θ))..(1 - η), Iintegrand ε ω) := by
          rw [hcomp]
      _ = ((ε / 3) * ε ^ ((5 : ℝ) / 6) * ε⁻¹) *
            ∫ ω in (ε * (1 + θ))..(1 - η), Iintegrand ε ω := by ring
      _ = (ε ^ ((5 : ℝ) / 6) / 3) *
            ∫ ω in (ε * (1 + θ))..(1 - η), Iintegrand ε ω := by rw [hpow]
  linarith [hmono, hsubst]

theorem nonpos_of_le_nat_sixth {x C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 4 ≤ n → x ≤ C * (n : ℝ) ^ (-((1 : ℝ) / 6))) : x ≤ 0 := by
  by_contra hx
  have hx0 : 0 < x := lt_of_not_ge hx
  have habs : ∀ n : ℕ, 4 ≤ n → |x| ≤ C * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
    intro n hn
    rw [abs_of_pos hx0]
    exact h n hn
  have := eq_zero_of_le_nat_sixth hC habs
  linarith

set_option maxHeartbeats 800000 in
theorem Eone_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    (∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1)) ≤
      (168 : ℝ) / 100 * ε ^ ((5 : ℝ) / 6) := by
  have hx :
      (∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1)) -
          (168 : ℝ) / 100 * ε ^ ((5 : ℝ) / 6) ≤ 0 := by
    refine nonpos_of_le_nat_sixth
      (x := (∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1)) -
        (168 : ℝ) / 100 * ε ^ ((5 : ℝ) / 6))
      (C := 40 * (1 + ε ^ ((5 : ℝ) / 6))) ?_ ?_
    · exact mul_nonneg (by norm_num)
        (add_nonneg (by norm_num) (Real.rpow_nonneg hε0.le _))
    · intro n hn
      have hn0 : (0 : ℝ) < n :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn)
      have hθ : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
      have hη1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (2 : ℕ) ≤ 4) hn)
        have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        simpa using this
      have hfit : ε * (1 + (n : ℝ)⁻¹) + (n : ℝ)⁻¹ < 1 := by
        have : ε * (1 + (n : ℝ)⁻¹) ≤ (1 / 5) * (1 + 1 / 2) := by
          nlinarith [hε, hη1]
        nlinarith
      have hI := I_window_le hε0 hε hθ hθ hη1 hfit
      have hW := Eone_window_le hε0 hε hθ hθ hη1 hfit
      have hnear := Eone_near_le hε0 hε hθ hη1
      have hfar := Eone_far_le hε0 hε hθ hη1
      have hE := intervalIntegrable_Eone hε0 hε
      have hab1 : (1 : ℝ) ≤ 1 + (n : ℝ)⁻¹ := by linarith
      have hab2 : 1 + (n : ℝ)⁻¹ ≤ (1 - (n : ℝ)⁻¹) / ε := by
        have : ε * (1 + (n : ℝ)⁻¹) ≤ 1 - (n : ℝ)⁻¹ := by linarith [hfit]
        exact (le_div_iff₀ hε0).mpr (by linarith)
      have hab3 : (1 - (n : ℝ)⁻¹) / ε ≤ 1 / ε :=
        div_le_div_of_nonneg_right (by linarith) hε0.le
      have h1 : IntervalIntegrable
          (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1)) volume 1 (1 + (n : ℝ)⁻¹) :=
        hE.mono (by
          rw [uIcc_of_le hab1, uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 / ε)]
          exact Icc_subset_Icc le_rfl (le_trans hab2 hab3)) le_rfl
      have h2 : IntervalIntegrable
          (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
          volume (1 + (n : ℝ)⁻¹) ((1 - (n : ℝ)⁻¹) / ε) :=
        hE.mono (by
          rw [uIcc_of_le hab2, uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 / ε)]
          exact Icc_subset_Icc hab1 hab3) le_rfl
      have h3 : IntervalIntegrable
          (fun υ : ℝ => |Nfun υ| * (Mweight ε υ - 1))
          volume ((1 - (n : ℝ)⁻¹) / ε) (1 / ε) :=
        hE.mono (by
          rw [uIcc_of_le hab3, uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 / ε)]
          exact Icc_subset_Icc (le_trans hab1 hab2) le_rfl) le_rfl
      have hsplit := integral_add_adjacent_intervals h1 (h2.trans h3)
      have hsplit' := integral_add_adjacent_intervals h2 h3
      have hIω : (∫ ω in (ε * (1 + (n : ℝ)⁻¹))..(1 - (n : ℝ)⁻¹), Iintegrand ε ω) ≤
          2 * ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) * (226 : ℝ) / 100 := by
        simpa [Iintegrand] using hI
      have hwin :
          (∫ υ in (1 + (n : ℝ)⁻¹)..((1 - (n : ℝ)⁻¹) / ε),
              |Nfun υ| * (Mweight ε υ - 1)) ≤
            (168 : ℝ) / 100 * ε ^ ((5 : ℝ) / 6) := by
        have hsc : (ε ^ ((5 : ℝ) / 6) / 3) *
            (2 * ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) * (226 : ℝ) / 100) ≤
              (168 : ℝ) / 100 * ε ^ ((5 : ℝ) / 6) := by
          have hcbrt := four_fifths_neg_cbrt_le
          have hεnn := Real.rpow_nonneg hε0.le ((5 : ℝ) / 6)
          have hnum : (2 : ℝ) / 3 * ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) *
              (226 / 100) ≤ 168 / 100 := by nlinarith [hcbrt]
          have hrew : (ε ^ ((5 : ℝ) / 6) / 3) *
              (2 * ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) * (226 : ℝ) / 100) =
                ε ^ ((5 : ℝ) / 6) * ((2 / 3) *
                  ((4 : ℝ) / 5) ^ (-((1 : ℝ) / 3)) * (226 / 100)) := by ring
          nlinarith [hrew, hnum, hεnn]
        nlinarith [hW, hIω, hsc, Real.rpow_nonneg hε0.le ((5 : ℝ) / 6)]
      have hinv2 : ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4) hn)
      have h23 : (n : ℝ) ^ (-((2 : ℝ) / 3)) ≤ (n : ℝ) ^ (-((1 : ℝ) / 6)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h12 : √((n : ℝ)⁻¹) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [sqrt_eq_rpow, Real.inv_rpow (Nat.cast_nonneg n),
          Real.rpow_neg (Nat.cast_nonneg n)]
      have h12le : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (n : ℝ) ^ (-((1 : ℝ) / 6)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hrem :
          10 * ε ^ ((5 : ℝ) / 6) * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) +
            16 * ε ^ ((5 : ℝ) / 6) * √((n : ℝ)⁻¹) ≤
              40 * (1 + ε ^ ((5 : ℝ) / 6)) * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
        rw [hinv2, h12]
        nlinarith [h23, h12le, Real.rpow_nonneg (Nat.cast_nonneg n) (-((1 : ℝ) / 6)),
          Real.rpow_nonneg hε0.le ((5 : ℝ) / 6)]
      have hsum :
          (∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1)) ≤
            (168 : ℝ) / 100 * ε ^ ((5 : ℝ) / 6) +
              10 * ε ^ ((5 : ℝ) / 6) * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) +
                16 * ε ^ ((5 : ℝ) / 6) * √((n : ℝ)⁻¹) := by
        linarith [hsplit, hsplit', hnear, hwin, hfar]
      linarith [hsum, hrem]
  linarith [hx]

theorem Mfun_ge {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    Beta - 2 * ε ^ ((5 : ℝ) / 6) ≤ Mfun ε := by
  have hde := Mfun_decomp hε0 hε
  have hunit := integral_N_to_inv_eps hε0 hε
  have hT := Tfun_ge hε0 (le_trans hε (by norm_num))
  have hEhalf := E_half_le hε0 hε
  have hEone := Eone_le hε0 hε
  have : (∫ υ in (0 : ℝ)..(1 / ε), Nfun υ) -
        (∫ υ in ((1 : ℝ) / 2)..1, |Nfun υ| * (Mweight ε υ - 1)) -
          ∫ υ in (1 : ℝ)..(1 / ε), |Nfun υ| * (Mweight ε υ - 1) ≥
      Beta - 2 * ε ^ ((5 : ℝ) / 6) := by
    rw [hunit]
    nlinarith [hT, hEhalf, hEone, Real.rpow_nonneg hε0.le ((5 : ℝ) / 6)]
  linarith [hde, this]

theorem delta_prime_route1 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    Beta - 2 * ε ^ ((5 : ℝ) / 6) ≤ Mfun ε :=
  Mfun_ge hε0 hε

end LeanEhpD3.DeltaPrimeBound

