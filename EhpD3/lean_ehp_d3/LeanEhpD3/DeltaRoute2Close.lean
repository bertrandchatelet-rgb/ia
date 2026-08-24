import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound
import LeanEhpD3.GammaBeta
import LeanEhpD3.DeltaRoute2
import LeanEhpD3.DeltaRoute2Lambda
import LeanEhpD3.DeltaRoute2Gap

/-!
# Route 2 closure — unconditional `Λ ≤ Λ♯`

Integrability of `Λ` / chord majorant, evaluation of the three incomplete Beta
slices, and discharge of `Λ(a) ≤ Λ♯(a)` for `0 < a < 1`.
-/

set_option maxHeartbeats 800000

namespace LeanEhpD3.DeltaRoute2

open Real Complex MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound LeanEhpD3.GammaBeta

/-! ## Continuity helpers -/

theorem icc_half_subset {a : ℝ} (ha0 : 0 < a) : Icc (a / 2) a ⊆ Icc (0 : ℝ) a :=
  Icc_subset_Icc (half_pos ha0).le le_rfl

theorem cont_one_sub_neg_half_Icc {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) :
    ContinuousOn (fun x : ℝ => (1 - x) ^ (-(1 : ℝ) / 2)) (Icc (0 : ℝ) a) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  refine Or.inl ?_
  intro h
  linarith [hx.2, sub_eq_zero.mp h]

theorem cont_chordMaj_Icc {a : ℝ} (_ha0 : 0 ≤ a) :
    ContinuousOn (chordMaj a) (Icc (0 : ℝ) a) := by
  unfold chordMaj mu
  fun_prop

theorem cont_ax_neg_third_left {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3)) (Icc (0 : ℝ) (a / 2)) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  refine Or.inl ?_
  intro h
  linarith [hx.2, sub_eq_zero.mp h, half_pos ha0]

theorem cont_x_neg_half {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (Icc (a / 2) a) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (ne_of_gt (lt_of_lt_of_le (half_pos ha0) hx.1))

theorem cont_x_half {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (Icc (a / 2) a) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (ne_of_gt (lt_of_lt_of_le (half_pos ha0) hx.1))

theorem cont_x_three_halves {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn (fun x : ℝ => x ^ ((3 : ℝ) / 2)) (Icc (a / 2) a) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (ne_of_gt (lt_of_lt_of_le (half_pos ha0) hx.1))

/-! ## Power-slice integrability (three concrete slices) -/

theorem intervalIntegrable_power_slice0_left {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2))
      volume 0 (a / 2) := by
  have h := (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).mul_continuousOn (by
    rw [uIcc_of_le (half_pos ha0).le]
    exact cont_ax_neg_third_left ha0)
  convert h using 1
  ext x
  ring

theorem intervalIntegrable_power_slice1_left {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2))
      volume 0 (a / 2) := by
  have h := (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).mul_continuousOn (by
    rw [uIcc_of_le (half_pos ha0).le]
    exact cont_ax_neg_third_left ha0)
  convert h using 1
  ext x
  ring

theorem intervalIntegrable_power_slice2_left {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2))
      volume 0 (a / 2) := by
  have h := (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < (3 : ℝ) / 2)).mul_continuousOn (by
    rw [uIcc_of_le (half_pos ha0).le]
    exact cont_ax_neg_third_left ha0)
  convert h using 1
  ext x
  ring

theorem intervalIntegrable_power_slice0_right {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2))
      volume (a / 2) a := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 3))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left a
  have e0 : a - 0 = a := sub_zero a
  have e1 : a - a / 2 = a / 2 := by ring
  rw [e0, e1] at hshift
  have hc : ContinuousOn (fun x : ℝ => x ^ (-(1 : ℝ) / 2))
      (uIcc (a / 2) a) := by
    rw [uIcc_of_le (by linarith : a / 2 ≤ a)]
    exact cont_x_neg_half ha0
  exact hshift.symm.mul_continuousOn hc

theorem intervalIntegrable_power_slice1_right {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2))
      volume (a / 2) a := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 3))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left a
  have e0 : a - 0 = a := sub_zero a
  have e1 : a - a / 2 = a / 2 := by ring
  rw [e0, e1] at hshift
  have hc : ContinuousOn (fun x : ℝ => x ^ ((1 : ℝ) / 2))
      (uIcc (a / 2) a) := by
    rw [uIcc_of_le (by linarith : a / 2 ≤ a)]
    exact cont_x_half ha0
  exact hshift.symm.mul_continuousOn hc

theorem intervalIntegrable_power_slice2_right {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2))
      volume (a / 2) a := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 3))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left a
  have e0 : a - 0 = a := sub_zero a
  have e1 : a - a / 2 = a / 2 := by ring
  rw [e0, e1] at hshift
  have hc : ContinuousOn (fun x : ℝ => x ^ ((3 : ℝ) / 2))
      (uIcc (a / 2) a) := by
    rw [uIcc_of_le (by linarith : a / 2 ≤ a)]
    exact cont_x_three_halves ha0
  exact hshift.symm.mul_continuousOn hc

theorem intervalIntegrable_power_slice0 {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2))
      volume 0 a :=
  (intervalIntegrable_power_slice0_left ha0).trans
    (intervalIntegrable_power_slice0_right ha0)

theorem intervalIntegrable_power_slice1 {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2))
      volume 0 a :=
  (intervalIntegrable_power_slice1_left ha0).trans
    (intervalIntegrable_power_slice1_right ha0)

theorem intervalIntegrable_power_slice2 {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2))
      volume 0 a :=
  (intervalIntegrable_power_slice2_left ha0).trans
    (intervalIntegrable_power_slice2_right ha0)

/-! ## Integrability of `Λ` and the chord majorant -/

theorem cont_lambda_weight_left {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * (1 - x) ^ (-(1 : ℝ) / 2))
      (uIcc (0 : ℝ) (a / 2)) := by
  rw [uIcc_of_le (half_pos ha0).le]
  exact (cont_ax_neg_third_left ha0).mul
    ((cont_one_sub_neg_half_Icc (half_pos ha0).le
      (lt_trans (half_lt_self ha0) ha1)))

theorem intervalIntegrable_lambda_left {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (lambdaIntegrand a) volume 0 (a / 2) := by
  have hr : IntervalIntegrable (fun x : ℝ => x ^ (-(1 : ℝ) / 2))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmul := hr.mul_continuousOn (cont_lambda_weight_left ha0 ha1)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  simp only [lambdaIntegrand]
  ring

theorem cont_lambda_weight_right {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn
      (fun x : ℝ => x ^ (-(1 : ℝ) / 2) * (1 - x) ^ (-(1 : ℝ) / 2))
      (uIcc (a / 2) a) := by
  rw [uIcc_of_le (by linarith : a / 2 ≤ a)]
  exact (cont_x_neg_half ha0).mul
    (cont_one_sub_neg_half_Icc ha0.le ha1 |>.mono (icc_half_subset ha0))

theorem intervalIntegrable_lambda_right {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (lambdaIntegrand a) volume (a / 2) a := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 3))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left a
  have e0 : a - 0 = a := sub_zero a
  have e1 : a - a / 2 = a / 2 := by ring
  rw [e0, e1] at hshift
  have hmul := hshift.symm.mul_continuousOn (cont_lambda_weight_right ha0 ha1)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x _hx
  simp only [lambdaIntegrand]
  ring

theorem intervalIntegrable_lambda {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (lambdaIntegrand a) volume 0 a :=
  (intervalIntegrable_lambda_left ha0 ha1).trans
    (intervalIntegrable_lambda_right ha0 ha1)

theorem cont_maj_weight_left {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn
      (fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * chordMaj a x)
      (uIcc (0 : ℝ) (a / 2)) := by
  rw [uIcc_of_le (half_pos ha0).le]
  exact (cont_ax_neg_third_left ha0).mul
    (cont_chordMaj_Icc ha0.le |>.mono
      (Icc_subset_Icc le_rfl (half_le_self ha0.le)))

theorem intervalIntegrable_lambdaMaj_left {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable (lambdaMajIntegrand a) volume 0 (a / 2) := by
  have hr : IntervalIntegrable (fun x : ℝ => x ^ (-(1 : ℝ) / 2))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmul := hr.mul_continuousOn (cont_maj_weight_left ha0)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  simp only [lambdaMajIntegrand]
  ring

theorem cont_maj_weight_right {a : ℝ} (ha0 : 0 < a) :
    ContinuousOn
      (fun x : ℝ => x ^ (-(1 : ℝ) / 2) * chordMaj a x)
      (uIcc (a / 2) a) := by
  rw [uIcc_of_le (by linarith : a / 2 ≤ a)]
  exact (cont_x_neg_half ha0).mul
    (cont_chordMaj_Icc ha0.le |>.mono (icc_half_subset ha0))

theorem intervalIntegrable_lambdaMaj_right {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable (lambdaMajIntegrand a) volume (a / 2) a := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 3))
      volume 0 (a / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left a
  have e0 : a - 0 = a := sub_zero a
  have e1 : a - a / 2 = a / 2 := by ring
  rw [e0, e1] at hshift
  have hmul := hshift.symm.mul_continuousOn (cont_maj_weight_right ha0)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  simp only [lambdaMajIntegrand]
  ring

theorem intervalIntegrable_lambdaMaj {a : ℝ} (ha0 : 0 < a) :
    IntervalIntegrable (lambdaMajIntegrand a) volume 0 a :=
  (intervalIntegrable_lambdaMaj_left ha0).trans
    (intervalIntegrable_lambdaMaj_right ha0)

/-! ## Unit Beta slices -/

theorem unit_slice0_eq_Beta :
    (∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ (-(1 : ℝ) / 2)) = Beta := by
  have hβ : (∫ x in (0 : ℝ)..1, betaKernel ((1 : ℝ) / 2) ((2 : ℝ) / 3) x) = Beta := by
    have h := betaIntegral_half
    have hbi := betaIntegral_eq_ofReal ((1 : ℝ) / 2) ((2 : ℝ) / 3)
    apply Complex.ofReal_injective
    rw [← hbi, h]
  have hEq : EqOn
      (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3) * u ^ (-(1 : ℝ) / 2))
      (betaKernel ((1 : ℝ) / 2) ((2 : ℝ) / 3))
      (uIcc (0 : ℝ) 1) := by
    intro u hu
    simp only [betaKernel]
    ring_nf
  rw [intervalIntegral.integral_congr hEq]
  exact hβ

theorem integral_betaKernel_32 :
    (∫ x in (0 : ℝ)..1, betaKernel ((3 : ℝ) / 2) ((2 : ℝ) / 3) x) = Beta32 := by
  have hγ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by simp : (0 : ℝ) < Complex.re ↑((3 : ℝ) / 2))
    (by simp : (0 : ℝ) < Complex.re ↑((2 : ℝ) / 3))
  have hadd : (↑((3 : ℝ) / 2) : ℂ) + ↑((2 : ℝ) / 3) = ↑((13 : ℝ) / 6) := by
    rw [← Complex.ofReal_add]; congr 1; ring
  have hbi := betaIntegral_eq_ofReal ((3 : ℝ) / 2) ((2 : ℝ) / 3)
  rw [hadd, hbi, Gamma_ofReal_three_halves, Gamma_ofReal_two_thirds,
    Complex.Gamma_ofReal ((13 : ℝ) / 6)] at hγ
  have hden : Real.Gamma ((13 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hprod : Real.Gamma ((3 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) =
      Real.Gamma ((13 : ℝ) / 6) *
        (∫ x in (0 : ℝ)..1, betaKernel ((3 : ℝ) / 2) ((2 : ℝ) / 3) x) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul] using hγ
  have hform := B32_Gamma
  have : (∫ x in (0 : ℝ)..1, betaKernel ((3 : ℝ) / 2) ((2 : ℝ) / 3) x) =
      Real.Gamma ((3 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) / Real.Gamma ((13 : ℝ) / 6) := by
    field_simp [hden]
    linarith [hprod]
  rw [this, hform]
  rfl

theorem integral_betaKernel_52 :
    (∫ x in (0 : ℝ)..1, betaKernel ((5 : ℝ) / 2) ((2 : ℝ) / 3) x) = Beta52 := by
  have hγ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by simp : (0 : ℝ) < Complex.re ↑((5 : ℝ) / 2))
    (by simp : (0 : ℝ) < Complex.re ↑((2 : ℝ) / 3))
  have hadd : (↑((5 : ℝ) / 2) : ℂ) + ↑((2 : ℝ) / 3) = ↑((19 : ℝ) / 6) := by
    rw [← Complex.ofReal_add]; congr 1; ring
  have hbi := betaIntegral_eq_ofReal ((5 : ℝ) / 2) ((2 : ℝ) / 3)
  rw [hadd, hbi, Complex.Gamma_ofReal ((5 : ℝ) / 2), Gamma_ofReal_two_thirds,
    Complex.Gamma_ofReal ((19 : ℝ) / 6)] at hγ
  have hden : Real.Gamma ((19 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hprod : Real.Gamma ((5 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) =
      Real.Gamma ((19 : ℝ) / 6) *
        (∫ x in (0 : ℝ)..1, betaKernel ((5 : ℝ) / 2) ((2 : ℝ) / 3) x) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul] using hγ
  have hform := B52_Gamma
  have : (∫ x in (0 : ℝ)..1, betaKernel ((5 : ℝ) / 2) ((2 : ℝ) / 3) x) =
      Real.Gamma ((5 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) / Real.Gamma ((19 : ℝ) / 6) := by
    field_simp [hden]
    linarith [hprod]
  rw [this, hform]
  rfl

theorem unit_slice1_eq_Beta32 :
    (∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ ((1 : ℝ) / 2)) = Beta32 := by
  have hEq : EqOn
      (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3) * u ^ ((1 : ℝ) / 2))
      (betaKernel ((3 : ℝ) / 2) ((2 : ℝ) / 3))
      (uIcc (0 : ℝ) 1) := by
    intro u hu
    simp only [betaKernel]
    ring_nf
  rw [intervalIntegral.integral_congr hEq, integral_betaKernel_32]

theorem unit_slice2_eq_Beta52 :
    (∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ ((3 : ℝ) / 2)) = Beta52 := by
  have hEq : EqOn
      (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3) * u ^ ((3 : ℝ) / 2))
      (betaKernel ((5 : ℝ) / 2) ((2 : ℝ) / 3))
      (uIcc (0 : ℝ) 1) := by
    intro u hu
    simp only [betaKernel]
    ring_nf
  rw [intervalIntegral.integral_congr hEq, integral_betaKernel_52]

/-! ## Evaluated power slices -/

theorem power_slice0 {a : ℝ} (ha0 : 0 < a) :
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2)) =
      a ^ ((1 : ℝ) / 6) * Beta := by
  have h := power_slice_subst (a := a) (n := (0 : ℝ)) ha0
  have hpow : (0 : ℝ) - (1 : ℝ) / 2 = -(1 : ℝ) / 2 := by ring
  have happ : (0 : ℝ) + (1 : ℝ) / 6 = (1 : ℝ) / 6 := by ring
  calc
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2))
        = ∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((0 : ℝ) - (1 : ℝ) / 2) := by
          congr 1; funext x; rw [hpow]
    _ = a ^ ((1 : ℝ) / 6) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ (-(1 : ℝ) / 2) := by
          rw [h, happ, congrArg (fun f : ℝ → ℝ => ∫ u in (0 : ℝ)..1, f u)
            (funext fun u => by rw [hpow])]
    _ = a ^ ((1 : ℝ) / 6) * Beta := by rw [unit_slice0_eq_Beta]

theorem power_slice1 {a : ℝ} (ha0 : 0 < a) :
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) =
      a ^ ((7 : ℝ) / 6) * Beta32 := by
  have h := power_slice_subst (a := a) (n := (1 : ℝ)) ha0
  have hpow : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by ring
  have happ : (1 : ℝ) + (1 : ℝ) / 6 = (7 : ℝ) / 6 := by ring
  calc
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2))
        = ∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) - (1 : ℝ) / 2) := by
          congr 1; funext x; rw [hpow]
    _ = a ^ ((7 : ℝ) / 6) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ ((1 : ℝ) / 2) := by
          rw [h, happ, congrArg (fun f : ℝ → ℝ => ∫ u in (0 : ℝ)..1, f u)
            (funext fun u => by rw [hpow])]
    _ = a ^ ((7 : ℝ) / 6) * Beta32 := by rw [unit_slice1_eq_Beta32]

theorem power_slice2 {a : ℝ} (ha0 : 0 < a) :
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)) =
      a ^ ((13 : ℝ) / 6) * Beta52 := by
  have h := power_slice_subst (a := a) (n := (2 : ℝ)) ha0
  have hpow : (2 : ℝ) - (1 : ℝ) / 2 = (3 : ℝ) / 2 := by ring
  have happ : (2 : ℝ) + (1 : ℝ) / 6 = (13 : ℝ) / 6 := by ring
  calc
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2))
        = ∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) - (1 : ℝ) / 2) := by
          congr 1; funext x; rw [hpow]
    _ = a ^ ((13 : ℝ) / 6) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ ((3 : ℝ) / 2) := by
          rw [h, happ, congrArg (fun f : ℝ → ℝ => ∫ u in (0 : ℝ)..1, f u)
            (funext fun u => by rw [hpow])]
    _ = a ^ ((13 : ℝ) / 6) * Beta52 := by rw [unit_slice2_eq_Beta52]

/-! ## Chord majorant splits into the three slices -/

theorem rpow_neg_half_mul_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 : ℝ) / 2) * x ^ 2 = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with h | hx0
  · subst h
    simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0),
      Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · have h2 : (x : ℝ) ^ (2 : ℝ) = x ^ 2 := by
      rw [← Real.rpow_natCast]; rfl
    have := Real.rpow_add hx0 (-(1 : ℝ) / 2) (2 : ℝ)
    have hsum : (-(1 : ℝ) / 2) + 2 = (3 : ℝ) / 2 := by ring
    rw [← h2, ← this, hsum]

theorem rpow_neg_half_mul_self_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 : ℝ) / 2) * x = x ^ ((1 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with h | hx0
  · subst h
    simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0),
      Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)]
  · have hsum : (-(1 : ℝ) / 2) + 1 = (1 : ℝ) / 2 := by ring
    calc
      x ^ (-(1 : ℝ) / 2) * x
          = x ^ (-(1 : ℝ) / 2) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hx0 (-(1 : ℝ) / 2) (1 : ℝ), hsum]

theorem lambdaMaj_pointwise {a x : ℝ} (hx : 0 ≤ x) :
    lambdaMajIntegrand a x =
      (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) +
        (1 / 2) * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) +
        mu a * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)) := by
  simp only [lambdaMajIntegrand, chordMaj]
  have h1 := rpow_neg_half_mul_self_nonneg hx
  have h2 := rpow_neg_half_mul_sq hx
  -- Expand fac * (1 + x/2 + μ x²)
  calc
    (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) * (1 + x / 2 + mu a * x ^ 2)
        = (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) +
            (a - x) ^ (-(1 : ℝ) / 3) * (x ^ (-(1 : ℝ) / 2) * (x / 2)) +
            (a - x) ^ (-(1 : ℝ) / 3) * (x ^ (-(1 : ℝ) / 2) * (mu a * x ^ 2)) := by
          ring
    _ = (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) +
            (1 / 2) * ((a - x) ^ (-(1 : ℝ) / 3) * (x ^ (-(1 : ℝ) / 2) * x)) +
            mu a * ((a - x) ^ (-(1 : ℝ) / 3) * (x ^ (-(1 : ℝ) / 2) * x ^ 2)) := by
          ring
    _ = (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) +
            (1 / 2) * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) +
            mu a * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)) := by
          rw [h1, h2]

theorem lambdaMaj_split {a : ℝ} (ha0 : 0 < a) :
    (∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x) =
      (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2)) +
        (1 / 2) * (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) +
        mu a * ∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2) := by
  have h0 := intervalIntegrable_power_slice0 ha0
  have h1 := intervalIntegrable_power_slice1 ha0
  have h2 := intervalIntegrable_power_slice2 ha0
  have hcongr :
      EqOn (lambdaMajIntegrand a)
        (fun x =>
          (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) +
            (1 / 2) * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) +
            mu a * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)))
        (uIcc (0 : ℝ) a) := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) a := by rwa [uIcc_of_le ha0.le] at hx
    exact lambdaMaj_pointwise hxI.1
  have hint :
      IntervalIntegrable
        (fun x =>
          (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) +
            (1 / 2) * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) +
            mu a * ((a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)))
        volume 0 a :=
    (h0.add (h1.const_mul (1 / 2))).add (h2.const_mul (mu a))
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (h0.add (h1.const_mul (1 / 2))) (h2.const_mul (mu a)),
    intervalIntegral.integral_add h0 (h1.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem lambdaMaj_eq_LambdaSharp {a : ℝ} (ha0 : 0 < a) :
    (∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x) = LambdaSharp a :=
  lambdaMaj_eq_LambdaSharp_of_slices ha0 (power_slice0 ha0) (power_slice1 ha0)
    (power_slice2 ha0) (lambdaMaj_split ha0)

/-- Unconditional chord comparison: `Λ(a) ≤ Λ♯(a)` for `0 < a < 1`. -/
theorem Lambda_le_LambdaSharp_uncond {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Lambda a ≤ LambdaSharp a :=
  Lambda_le_LambdaSharp ha0 ha1 (intervalIntegrable_lambda ha0 ha1)
    (intervalIntegrable_lambdaMaj ha0) (lambdaMaj_eq_LambdaSharp ha0)

end LeanEhpD3.DeltaRoute2
