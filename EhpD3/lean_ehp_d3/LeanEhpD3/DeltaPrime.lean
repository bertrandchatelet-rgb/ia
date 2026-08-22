import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound
import LeanEhpD3.LemmaPsi

/-!
# Theorem Δ′ — profile `M(ε)` (`proof_d3_en.md` Part VII §3)

`M(ε) = ∫₀^{1/ε} N(υ) (1-ευ)^{-1/2} dυ` with
`N(υ) = υ^{-1/2} (υ^{-1/3} − |υ-1|^{-1/3})`.

This file defines the integrand, identifies `N` with the Beta kernel on `(0,1)`,
proves `∫₀¹ N = 6 − B(1/2,2/3)`, and the tail minorant of Theorem Δ′ on finite
intervals `[1/ε, b]`.
-/

namespace LeanEhpD3.DeltaPrime

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound LeanEhpD3.LemmaPsi

/-! ## The profile `N` -/

/-- `N(υ) = υ^{-1/2} (υ^{-1/3} − |υ-1|^{-1/3})`. -/
noncomputable def Nfun (υ : ℝ) : ℝ :=
  υ ^ (-((1 : ℝ) / 2)) *
    (υ ^ (-((1 : ℝ) / 3)) - |υ - 1| ^ (-((1 : ℝ) / 3)))

theorem abs_one_sub {υ : ℝ} (hυ1 : υ ≤ 1) : |υ - 1| = 1 - υ := by
  rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - υ)]

/-- On `(0,1)`, `|υ-1| = 1-υ` and `N` is the difference of Beta kernels. -/
theorem N_eq_unit {υ : ℝ} (hυ0 : 0 < υ) (hυ1 : υ < 1) :
    Nfun υ = υ ^ (-((5 : ℝ) / 6)) - betaFun υ := by
  have habs : |υ - 1| = 1 - υ := abs_one_sub (le_of_lt hυ1)
  have hpow : υ ^ (-((1 : ℝ) / 2)) * υ ^ (-((1 : ℝ) / 3)) =
      υ ^ (-((5 : ℝ) / 6)) := by
    rw [← Real.rpow_add hυ0]; ring_nf
  have hneg2 : -((1 : ℝ) / 2) = -(1 : ℝ) / 2 := by ring
  have hneg3 : -((1 : ℝ) / 3) = -(1 : ℝ) / 3 := by ring
  rw [hneg2, hneg3] at hpow
  simp only [Nfun, betaFun, habs, mul_sub, hneg2, hneg3]
  rw [hpow]

theorem N_eq_zero : Nfun 0 = 0 ^ (-((5 : ℝ) / 6)) - betaFun 0 := by
  simp only [Nfun, betaFun]
  rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
    Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  ring

theorem N_eq_one : Nfun 1 = (1 : ℝ) ^ (-((5 : ℝ) / 6)) - betaFun 1 := by
  have h1 : (1 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := Real.one_rpow _
  have h2 : (1 : ℝ) ^ (-((1 : ℝ) / 3)) = 1 := Real.one_rpow _
  have h3 : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
  have h4 : (1 : ℝ) ^ (-((5 : ℝ) / 6)) = 1 := Real.one_rpow _
  have h5 : (1 : ℝ) ^ (-(1 : ℝ) / 2) = 1 := Real.one_rpow _
  have h6 : (0 : ℝ) ^ (-(1 : ℝ) / 3) = 0 := Real.zero_rpow (by norm_num)
  simp only [Nfun, betaFun, sub_self, abs_zero, h1, h2, h3, h4, h5, h6]
  ring

theorem N_eq_uIcc {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) :
    Nfun x = x ^ (-((5 : ℝ) / 6)) - betaFun x := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · rw [← h0]; exact N_eq_zero
  · rcases eq_or_lt_of_le hx.2 with h1 | h1
    · rw [h1]; exact N_eq_one
    · exact N_eq_unit h0 h1

theorem N_pos_half {υ : ℝ} (hυ0 : 0 < υ) (hυ : υ < 1 / 2) :
    0 < Nfun υ := by
  have hυ1 : υ < 1 := lt_trans hυ (by norm_num)
  have hlt : υ < 1 - υ := by linarith
  have hpow : (1 - υ) ^ (-((1 : ℝ) / 3)) < υ ^ (-((1 : ℝ) / 3)) :=
    Real.rpow_lt_rpow_of_exponent_neg hυ0 hlt (by norm_num)
  have hsqrt : 0 < υ ^ (-((1 : ℝ) / 2)) := Real.rpow_pos_of_pos hυ0 _
  have habs : |υ - 1| = 1 - υ := abs_one_sub (le_of_lt hυ1)
  simp only [Nfun, habs]
  exact mul_pos hsqrt (sub_pos.mpr hpow)

theorem N_nonpos_half_one {υ : ℝ} (hυ : (1 : ℝ) / 2 ≤ υ) (hυ1 : υ < 1) :
    Nfun υ ≤ 0 := by
  have hυ0 : 0 < υ := lt_of_lt_of_le (by norm_num) hυ
  have habs : |υ - 1| = 1 - υ := abs_one_sub (le_of_lt hυ1)
  have hle : υ ^ (-((1 : ℝ) / 3)) ≤ (1 - υ) ^ (-((1 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < 1 - υ)
      (by linarith : 1 - υ ≤ υ) (by norm_num)
  have hsqrt : 0 ≤ υ ^ (-((1 : ℝ) / 2)) := (Real.rpow_pos_of_pos hυ0 _).le
  simp only [Nfun, habs]
  exact mul_nonpos_of_nonneg_of_nonpos hsqrt (sub_nonpos.mpr hle)

theorem N_neg_of_one_lt {υ : ℝ} (hυ : 1 < υ) : Nfun υ < 0 := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  have habs : |υ - 1| = υ - 1 := abs_of_pos (sub_pos.mpr hυ)
  have hlt : υ ^ (-((1 : ℝ) / 3)) < (υ - 1) ^ (-((1 : ℝ) / 3)) :=
    Real.rpow_lt_rpow_of_exponent_neg (sub_pos.mpr hυ) (by linarith) (by norm_num)
  have hsqrt : 0 < υ ^ (-((1 : ℝ) / 2)) := Real.rpow_pos_of_pos hυ0 _
  simp only [Nfun, habs]
  exact mul_neg_of_pos_of_neg hsqrt (sub_neg.mpr hlt)

theorem N_nonpos_of_one_le {υ : ℝ} (hυ : 1 < υ) : Nfun υ ≤ 0 :=
  le_of_lt (N_neg_of_one_lt hυ)

/-! ## `∫₀¹ N = 6 − B(1/2,2/3)` -/

theorem intervalIntegrable_rpow_neg_five_sixths :
    IntervalIntegrable (fun υ : ℝ => υ ^ (-((5 : ℝ) / 6))) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -((5 : ℝ) / 6))

theorem integral_rpow_neg_five_sixths :
    (∫ υ in (0 : ℝ)..1, υ ^ (-((5 : ℝ) / 6))) = 6 := by
  have h := integral_rpow (r := -((5 : ℝ) / 6))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (Or.inl (by norm_num : (-1 : ℝ) < -((5 : ℝ) / 6)))
  have h0 : (0 : ℝ) ^ (-((5 : ℝ) / 6) + 1) = 0 := by
    have : -((5 : ℝ) / 6) + 1 = (1 : ℝ) / 6 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have h1 : (1 : ℝ) ^ (-((5 : ℝ) / 6) + 1) = 1 := by
    have : -((5 : ℝ) / 6) + 1 = (1 : ℝ) / 6 := by ring
    rw [this, Real.one_rpow]
  have hden : -((5 : ℝ) / 6) + 1 = (1 : ℝ) / 6 := by ring
  rw [h, h0, h1, hden]
  ring

theorem intervalIntegrable_N_unit :
    IntervalIntegrable Nfun volume 0 1 := by
  have hdiff :
      IntervalIntegrable (fun υ : ℝ => υ ^ (-((5 : ℝ) / 6)) - betaFun υ)
        volume 0 1 :=
    intervalIntegrable_rpow_neg_five_sixths.sub intble
  refine hdiff.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc (0 : ℝ) 1 := by
    rwa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  rcases eq_or_lt_of_le hxI.2 with h1 | h1
  · rw [h1]; exact N_eq_one.symm
  · exact (N_eq_unit hxI.1 h1).symm

/-- `∫₀¹ N = 6 − B(½,⅔)`. -/
theorem integral_N_unit :
    (∫ υ in (0 : ℝ)..1, Nfun υ) = 6 - Beta := by
  have hint := intervalIntegrable_rpow_neg_five_sixths.sub intble
  rw [intervalIntegral.integral_congr (fun x hx => N_eq_uIcc hx),
    intervalIntegral.integral_sub intervalIntegrable_rpow_neg_five_sixths intble,
    integral_rpow_neg_five_sixths]
  rfl

/-! ## Tail minorant `|N(υ)| ≥ υ^{-11/6}/3` for `υ ≥ 2` -/

theorem absN_eq_of_one_lt {υ : ℝ} (hυ : 1 < υ) :
    |Nfun υ| =
      υ ^ (-((1 : ℝ) / 2)) *
        ((υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3))) := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  have habs : |υ - 1| = υ - 1 := abs_of_pos (sub_pos.mpr hυ)
  have hnum : 0 ≤ (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) := by
    have : υ ^ (-((1 : ℝ) / 3)) ≤ (υ - 1) ^ (-((1 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_exponent_nonpos (sub_pos.mpr hυ) (by linarith)
        (by norm_num)
    linarith
  have hsqrt : 0 ≤ υ ^ (-((1 : ℝ) / 2)) := (Real.rpow_pos_of_pos hυ0 _).le
  simp only [Nfun, habs]
  rw [abs_mul, abs_of_nonneg hsqrt, abs_sub_comm, abs_of_nonneg hnum]

/-- Mean-value lower bound: `(υ-1)^{-1/3} − υ^{-1/3} ≥ (1/3) υ^{-4/3}`. -/
theorem diff_rpow_neg_third {υ : ℝ} (hυ : 1 < υ) :
    (1 / 3) * υ ^ (-((4 : ℝ) / 3)) ≤
      (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  have hυ1 : 0 < υ - 1 := sub_pos.mpr hυ
  let f : ℝ → ℝ := fun t => t ^ (-((1 : ℝ) / 3))
  let f' : ℝ → ℝ := fun t => (-((1 : ℝ) / 3)) * t ^ (-((4 : ℝ) / 3))
  have hcont : ContinuousOn f (Icc (υ - 1) υ) :=
    ContinuousOn.rpow_const continuousOn_id
      (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hυ1 ht.1)))
  have hderiv : ∀ t ∈ Ioo (υ - 1) υ, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hυ1 ht.1
    have := Real.hasDerivAt_rpow_const (p := -((1 : ℝ) / 3)) (x := t)
      (Or.inl (ne_of_gt ht0))
    convert this using 1
    simp only [f']
    ring
  obtain ⟨ξ, hξI, hξ⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : υ - 1 < υ) hcont hderiv
  have hlen : υ - (υ - 1) = (1 : ℝ) := by ring
  have hmean : f υ - f (υ - 1) = f' ξ := by
    rw [hξ, hlen, div_one]
  have hξ0 : 0 < ξ := lt_trans hυ1 hξI.1
  have hξle : ξ ≤ υ := le_of_lt hξI.2
  have hcmp : υ ^ (-((4 : ℝ) / 3)) ≤ ξ ^ (-((4 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_exponent_nonpos hξ0 hξle (by norm_num)
  have hrewrite :
      (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) =
        (1 / 3) * ξ ^ (-((4 : ℝ) / 3)) := by
    simp only [f, f'] at hmean
    linarith
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left hcmp (by norm_num : (0 : ℝ) ≤ 1 / 3)

theorem absN_ge {υ : ℝ} (hυ : 2 ≤ υ) :
    (1 / 3) * υ ^ (-((11 : ℝ) / 6)) ≤ |Nfun υ| := by
  have hυ1 : 1 < υ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hυ
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ1
  rw [absN_eq_of_one_lt hυ1]
  have hdiff := diff_rpow_neg_third hυ1
  have hsqrt : 0 ≤ υ ^ (-((1 : ℝ) / 2)) := (Real.rpow_pos_of_pos hυ0 _).le
  have hmul :
      υ ^ (-((1 : ℝ) / 2)) * ((1 / 3) * υ ^ (-((4 : ℝ) / 3))) ≤
        υ ^ (-((1 : ℝ) / 2)) *
          ((υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3))) :=
    mul_le_mul_of_nonneg_left hdiff hsqrt
  have hpow : υ ^ (-((1 : ℝ) / 2)) * υ ^ (-((4 : ℝ) / 3)) =
      υ ^ (-((11 : ℝ) / 6)) := by
    rw [← Real.rpow_add hυ0]; ring_nf
  have hleft :
      υ ^ (-((1 : ℝ) / 2)) * ((1 / 3) * υ ^ (-((4 : ℝ) / 3))) =
        (1 / 3) * υ ^ (-((11 : ℝ) / 6)) := by
    calc
      υ ^ (-((1 : ℝ) / 2)) * ((1 / 3) * υ ^ (-((4 : ℝ) / 3)))
          = (1 / 3) * (υ ^ (-((1 : ℝ) / 2)) * υ ^ (-((4 : ℝ) / 3))) := by ring
      _ = (1 / 3) * υ ^ (-((11 : ℝ) / 6)) := by rw [hpow]
  rwa [← hleft]

/-- Mean-value upper bound: `(υ-1)^{-1/3} − υ^{-1/3} ≤ (1/3)(υ/2)^{-4/3}` for `υ≥2`. -/
theorem diff_rpow_neg_third_upper {υ : ℝ} (hυ : (2 : ℝ) ≤ υ) :
    (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) ≤
      ((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((4 : ℝ) / 3)) := by
  have hυ1 : 1 < υ := by linarith
  have hυ0 : 0 < υ := by linarith
  have hυ1' : 0 < υ - 1 := by linarith
  let f : ℝ → ℝ := fun t => t ^ (-((1 : ℝ) / 3))
  let f' : ℝ → ℝ := fun t => (-((1 : ℝ) / 3)) * t ^ (-((4 : ℝ) / 3))
  have hcont : ContinuousOn f (Icc (υ - 1) υ) :=
    ContinuousOn.rpow_const continuousOn_id
      (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hυ1' ht.1)))
  have hderiv : ∀ t ∈ Ioo (υ - 1) υ, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hυ1' ht.1
    have := Real.hasDerivAt_rpow_const (p := -((1 : ℝ) / 3)) (x := t)
      (Or.inl (ne_of_gt ht0))
    convert this using 1
    simp only [f']
    ring
  obtain ⟨ξ, hξI, hξ⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : υ - 1 < υ) hcont hderiv
  have hlen : υ - (υ - 1) = (1 : ℝ) := by ring
  have hmean : f υ - f (υ - 1) = f' ξ := by
    rw [hξ, hlen, div_one]
  have hrewrite :
      (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) =
        (1 / 3) * ξ ^ (-((4 : ℝ) / 3)) := by
    simp only [f, f'] at hmean
    linarith
  have hξ0 : 0 < ξ := lt_trans hυ1' hξI.1
  have hhalf : υ / 2 ≤ ξ := by
    have : υ / 2 ≤ υ - 1 := by linarith
    exact le_trans this (le_of_lt hξI.1)
  have hcmp : ξ ^ (-((4 : ℝ) / 3)) ≤ (υ / 2) ^ (-((4 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < υ / 2) hhalf (by norm_num)
  have hdiv : (υ / 2) ^ (-((4 : ℝ) / 3)) =
      (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((4 : ℝ) / 3)) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [Real.div_rpow hυ0.le (le_of_lt h2)]
    have : υ ^ (-((4 : ℝ) / 3)) / (2 : ℝ) ^ (-((4 : ℝ) / 3)) =
        υ ^ (-((4 : ℝ) / 3)) * (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [Real.rpow_neg (le_of_lt h2), div_inv_eq_mul]
    rw [this]
    ring
  rw [hrewrite]
  have : ((1 : ℝ) / 3) * ξ ^ (-((4 : ℝ) / 3)) ≤
      ((1 : ℝ) / 3) * ((2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((4 : ℝ) / 3))) :=
    mul_le_mul_of_nonneg_left (hcmp.trans_eq hdiv) (by norm_num)
  convert this using 1
  ring

theorem absN_le {υ : ℝ} (hυ : (2 : ℝ) ≤ υ) :
    |Nfun υ| ≤ 2 * υ ^ (-((11 : ℝ) / 6)) := by
  have hυ1 : 1 < υ := by linarith
  have hυ0 : 0 < υ := by linarith
  rw [absN_eq_of_one_lt hυ1]
  have hdiff := diff_rpow_neg_third_upper hυ
  have hsqrt : 0 ≤ υ ^ (-((1 : ℝ) / 2)) := (Real.rpow_pos_of_pos hυ0 _).le
  have hmul :
      υ ^ (-((1 : ℝ) / 2)) *
          ((υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3))) ≤
        υ ^ (-((1 : ℝ) / 2)) *
          (((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((4 : ℝ) / 3))) :=
    mul_le_mul_of_nonneg_left hdiff hsqrt
  have hpow : υ ^ (-((1 : ℝ) / 2)) * υ ^ (-((4 : ℝ) / 3)) =
      υ ^ (-((11 : ℝ) / 6)) := by
    rw [← Real.rpow_add hυ0]; ring_nf
  have hC : ((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 2 := by
    have h4 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    nlinarith
  have hright :
      υ ^ (-((1 : ℝ) / 2)) *
          (((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((4 : ℝ) / 3))) =
        ((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((11 : ℝ) / 6)) := by
    calc
      υ ^ (-((1 : ℝ) / 2)) *
            (((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((4 : ℝ) / 3)))
          = ((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) *
              (υ ^ (-((1 : ℝ) / 2)) * υ ^ (-((4 : ℝ) / 3))) := by ring
      _ = ((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((11 : ℝ) / 6)) := by
          rw [hpow]
  have : ((1 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) * υ ^ (-((11 : ℝ) / 6)) ≤
      2 * υ ^ (-((11 : ℝ) / 6)) :=
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hυ0.le _)
  rw [hright] at hmul
  exact le_trans hmul this

/-! ## Finite tail `∫_{1/ε}^b |N| ≥ (2/5)(ε^{5/6} − b^{-5/6})` -/

theorem div_neg_five_sixths (A B : ℝ) :
    (B - A) / (-((5 : ℝ) / 6)) = (6 / 5) * (A - B) := by
  have hne : (5 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

theorem integral_rpow_neg_eleven_sixths {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ υ in a..b, υ ^ (-((11 : ℝ) / 6))) =
      (6 / 5) * (a ^ (-((5 : ℝ) / 6)) - b ^ (-((5 : ℝ) / 6))) := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    intro hx
    linarith [hx.1, ha]
  have h := integral_rpow (r := -((11 : ℝ) / 6)) (a := a) (b := b)
    (Or.inr ⟨by norm_num, h0⟩)
  have hden : -((11 : ℝ) / 6) + 1 = -((5 : ℝ) / 6) := by ring
  rw [h, hden]
  exact div_neg_five_sixths _ _

/-- Partial tail of Theorem Δ′. -/
noncomputable def Tpartial (ε b : ℝ) : ℝ :=
  ∫ υ in (1 / ε)..b, |Nfun υ|

theorem intervalIntegrable_absN_ge_two {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun υ : ℝ => |Nfun υ|) volume a b := by
  have h2 : ∀ υ ∈ Icc a b, (2 : ℝ) ≤ υ := fun υ hv => le_trans ha hv.1
  have hpos : ∀ υ ∈ Icc a b, 0 < υ :=
    fun υ hv => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (h2 υ hv)
  have hcont : ContinuousOn (fun υ : ℝ => |Nfun υ|) (Icc a b) := by
    apply ContinuousOn.abs
    unfold Nfun
    apply ContinuousOn.mul
    · exact continuousOn_id.rpow_const fun υ hv => Or.inl (ne_of_gt (hpos υ hv))
    · apply ContinuousOn.sub
      · exact continuousOn_id.rpow_const fun υ hv => Or.inl (ne_of_gt (hpos υ hv))
      · refine (continuous_abs.comp_continuousOn
            (continuousOn_id.sub continuousOn_const)).rpow_const ?_
        intro υ hv
        have : (1 : ℝ) < υ := lt_of_lt_of_le (by norm_num) (h2 υ hv)
        exact Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt this)))
  have hset : uIcc a b = Icc a b := uIcc_of_le hab
  rw [← hset] at hcont
  exact hcont.intervalIntegrable

theorem one_div_eps_ge_two {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (2 : ℝ) ≤ 1 / ε :=
  (le_div_iff₀ hε0).mpr (by linarith)

theorem Tpartial_ge {ε b : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hb : 1 / ε ≤ b) :
    (2 / 5) * (ε ^ ((5 : ℝ) / 6) - b ^ (-((5 : ℝ) / 6))) ≤ Tpartial ε b := by
  have ha : (2 : ℝ) ≤ 1 / ε := one_div_eps_ge_two hε0 hε
  have h1ε : 0 < 1 / ε := by positivity
  have hf := intervalIntegrable_absN_ge_two ha hb
  have hr : IntervalIntegrable (fun υ : ℝ => υ ^ (-((11 : ℝ) / 6)))
      volume (1 / ε) b := by
    have hcont : ContinuousOn (fun υ : ℝ => υ ^ (-((11 : ℝ) / 6)))
        (uIcc (1 / ε) b) := by
      rw [uIcc_of_le hb]
      exact continuousOn_id.rpow_const fun υ hv =>
        Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
          (le_trans ha hv.1)))
    exact hcont.intervalIntegrable
  have hg' : IntervalIntegrable (fun υ : ℝ => (1 / 3) * υ ^ (-((11 : ℝ) / 6)))
      volume (1 / ε) b :=
    hr.const_mul ((1 : ℝ) / 3)
  have hmono :=
    intervalIntegral.integral_mono_on (hab := hb) (hf := hg') (hg := hf)
      (fun υ hυ => absN_ge (le_trans ha hυ.1))
  have hmul :
      (∫ υ in (1 / ε)..b, (1 / 3) * υ ^ (-((11 : ℝ) / 6))) =
        (1 / 3) * ∫ υ in (1 / ε)..b, υ ^ (-((11 : ℝ) / 6)) :=
    intervalIntegral.integral_const_mul _ _
  have hint := integral_rpow_neg_eleven_sixths h1ε hb
  have hpow : (1 / ε) ^ (-((5 : ℝ) / 6)) = ε ^ ((5 : ℝ) / 6) := by
    rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 1) hε0.le,
      Real.one_rpow, Real.rpow_neg hε0.le]
    field_simp
  simp only [Tpartial]
  have : (1 / 3) * ((6 / 5) * ((1 / ε) ^ (-((5 : ℝ) / 6)) - b ^ (-((5 : ℝ) / 6)))) =
      (2 / 5) * (ε ^ ((5 : ℝ) / 6) - b ^ (-((5 : ℝ) / 6))) := by
    rw [hpow]; ring
  linarith [hmono, hmul, hint, this]

/-- Weight of Theorem Δ: `(1-ευ)^{-1/2}`. -/
noncomputable def Mweight (ε υ : ℝ) : ℝ := (1 - ε * υ) ^ (-((1 : ℝ) / 2))

/-- Profile `M(ε)` of Theorem Δ. -/
noncomputable def Mfun (ε : ℝ) : ℝ :=
  ∫ υ in (0 : ℝ)..(1 / ε), Nfun υ * Mweight ε υ

end LeanEhpD3.DeltaPrime
