import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.BetaBound
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaHead
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaPrimeBound
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Head identification `Gint = Gof` (Lemma 2 + Theorem Δ)

`Υ(0) − Υ(ε) = ε^{1/6} M(ε)` by integrating `kernel_subst` after `x = ε υ`.
-/

namespace LeanEhpD3.CoareaIdent

open Real Set MeasureTheory intervalIntegral
open LeanEhpD3.Coarea LeanEhpD3.CoareaHead
open LeanEhpD3.DeltaPrime LeanEhpD3.DeltaPrimeBound
open LeanEhpD3.DeltaRoute1 LeanEhpD3.Geometric LeanEhpD3.TheoremZ
open LeanEhpD3.BetaBound

/-! ## Integrability of `Υ(0)` -/

theorem ups0_eq {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    upsilonIntegrand 0 x =
      x ^ (-((5 : ℝ) / 6)) * (1 - x) ^ (-((1 : ℝ) / 2)) := by
  have habs : |x - 0| = x := by rw [sub_zero, abs_of_pos hx]
  have h1 : 0 ≤ 1 - x := by linarith
  have hprod : (x * (1 - x)) ^ (-((1 : ℝ) / 2)) =
      x ^ (-((1 : ℝ) / 2)) * (1 - x) ^ (-((1 : ℝ) / 2)) :=
    mul_rpow (le_of_lt hx) h1
  have hpow : x ^ (-((1 : ℝ) / 3)) * x ^ (-((1 : ℝ) / 2)) =
      x ^ (-((5 : ℝ) / 6)) := by
    rw [← Real.rpow_add hx]; ring
  simp only [upsilonIntegrand, habs, hprod]
  rw [← mul_assoc, hpow]

theorem cont_one_sub_neg_half_half :
    ContinuousOn (fun x : ℝ => (1 - x) ^ (-((1 : ℝ) / 2))) (uIcc (0 : ℝ) (1 / 2)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (by
    have : x ≤ (1 : ℝ) / 2 := hx.2
    intro h; linarith [sub_eq_zero.mp h])

theorem intervalIntegrable_ups0_left :
    IntervalIntegrable (upsilonIntegrand 0) volume 0 (1 / 2) := by
  have hr : IntervalIntegrable (fun x : ℝ => x ^ (-((5 : ℝ) / 6)))
      volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -((5 : ℝ) / 6))
  have hmul := hr.mul_continuousOn cont_one_sub_neg_half_half
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc (0 : ℝ) (1 / 2) := by
    rwa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  exact (ups0_eq hxI.1 (lt_of_le_of_lt hxI.2 (by norm_num))).symm

theorem intervalIntegrable_ups0_right :
    IntervalIntegrable (upsilonIntegrand 0) volume (1 / 2) 1 := by
  have hr : IntervalIntegrable
      (fun y : ℝ => y ^ (-((1 : ℝ) / 2)) * (1 - y) ^ (-((5 : ℝ) / 6)))
      volume 0 (1 / 2) := by
    have hL : IntervalIntegrable (fun y : ℝ => y ^ (-((1 : ℝ) / 2)))
        volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hC : ContinuousOn (fun y : ℝ => (1 - y) ^ (-((5 : ℝ) / 6)))
        (uIcc (0 : ℝ) (1 / 2)) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply ContinuousOn.rpow_const (by fun_prop)
      intro y hy
      exact Or.inl (by
        have : y ≤ (1 : ℝ) / 2 := hy.2
        intro h; linarith [sub_eq_zero.mp h])
    exact hL.mul_continuousOn hC
  have hcomp := hr.comp_sub_left 1
  have e0 : (1 : ℝ) - (1 / 2) = 1 / 2 := by norm_num
  have e1 : (1 : ℝ) - 0 = 1 := by norm_num
  rw [e0, e1] at hcomp
  refine hcomp.symm.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc ((1 : ℝ) / 2) 1 := by
    rwa [uIoc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at hx
  have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hxI.1
  rcases lt_or_eq_of_le hxI.2 with hx1 | hx1
  · have hrefl : (1 - x) ^ (-((1 : ℝ) / 2)) * x ^ (-((5 : ℝ) / 6)) =
        upsilonIntegrand 0 x := by
      rw [ups0_eq hx0 hx1]
      ring
    -- `hcomp` is `f (1-x)` with `1-(1-x)=x`.
    have : (1 - x) ^ (-((1 : ℝ) / 2)) * (1 - (1 - x)) ^ (-((5 : ℝ) / 6)) =
        upsilonIntegrand 0 x := by
      rw [show (1 : ℝ) - (1 - x) = x by ring]
      exact hrefl
    exact this
  · -- Endpoint `x = 1`: both sides vanish (`0^r = 0`).
    have hz : (0 : ℝ) ^ (-((1 : ℝ) / 2)) = 0 := Real.zero_rpow (by norm_num)
    have hups : upsilonIntegrand 0 1 = 0 := by
      simp only [upsilonIntegrand]
      rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1), sub_self,
        mul_zero, hz, mul_zero]
    simp only [hx1, sub_self, hz, hups, zero_mul]

theorem intervalIntegrable_ups0 :
    IntervalIntegrable (upsilonIntegrand 0) volume 0 1 :=
  intervalIntegrable_ups0_left.trans intervalIntegrable_ups0_right

/-! ## Integrability of `Υ(ε)` on four compact pieces -/

theorem abs_sub_eps_left {ε x : ℝ} (hε : 0 ≤ ε) (hx : x ≤ ε / 2) :
    |x - ε| = ε - x ∧ ε / 2 ≤ |x - ε| := by
  have hxε : x ≤ ε := le_trans hx (by linarith [hε])
  have habs : |x - ε| = ε - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxε), neg_sub]
  have hge : ε / 2 ≤ ε - x := by linarith
  exact ⟨habs, by rwa [habs]⟩

theorem abs_sub_eps_right {ε x : ℝ} (_hε : 0 < ε) (hε1 : ε < 1)
    (hx : (1 + ε) / 2 ≤ x) :
    |x - ε| = x - ε ∧ (1 - ε) / 2 ≤ |x - ε| := by
  have hxε : ε ≤ x := by linarith
  have habs : |x - ε| = x - ε := abs_of_nonneg (sub_nonneg.mpr hxε)
  have hge : (1 - ε) / 2 ≤ x - ε := by linarith
  exact ⟨habs, by rwa [habs]⟩

theorem cont_abs_cbrt_left {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    ContinuousOn
      (fun x : ℝ => |x - ε| ^ (-((1 : ℝ) / 3)) * (1 - x) ^ (-((1 : ℝ) / 2)))
      (uIcc (0 : ℝ) (ε / 2)) := by
  have hhalf : (0 : ℝ) ≤ ε / 2 := by positivity
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const
    · exact ContinuousOn.abs (continuousOn_id.sub continuousOn_const)
    · intro x hx
      refine Or.inl ?_
      rw [uIcc_of_le hhalf] at hx
      exact ne_of_gt (lt_of_lt_of_le (half_pos hε) (abs_sub_eps_left hε.le hx.2).2)
  · apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    refine Or.inl ?_
    rw [uIcc_of_le hhalf] at hx
    intro h
    have : x ≤ ε / 2 := hx.2
    linarith [sub_eq_zero.mp h, hεw]

theorem intervalIntegrable_upsε_left {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (upsilonIntegrand ε) volume 0 (ε / 2) := by
  have hhalf : (0 : ℝ) ≤ ε / 2 := by positivity
  have hr : IntervalIntegrable (fun x : ℝ => x ^ (-((1 : ℝ) / 2)))
      volume 0 (ε / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hmul := hr.mul_continuousOn (cont_abs_cbrt_left hε hεw)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc (0 : ℝ) (ε / 2) := by rwa [uIoc_of_le hhalf] at hx
  have h1 : 0 < 1 - x := by linarith [hxI.2, hεw]
  have hprod : (x * (1 - x)) ^ (-((1 : ℝ) / 2)) =
      x ^ (-((1 : ℝ) / 2)) * (1 - x) ^ (-((1 : ℝ) / 2)) :=
    mul_rpow (le_of_lt hxI.1) (le_of_lt h1)
  simp only [upsilonIntegrand, hprod]
  ring

theorem cont_weight_mid {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (fun x : ℝ => (x * (1 - x)) ^ (-((1 : ℝ) / 2)))
      (uIcc (ε / 2) ε) := by
  have hhalfε : ε / 2 ≤ ε := by linarith
  apply ContinuousOn.rpow_const
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro x hx
    refine Or.inl ?_
    rw [uIcc_of_le hhalfε] at hx
    have hx0 : 0 < x := lt_of_lt_of_le (half_pos hε) hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hε1
    exact ne_of_gt (mul_pos hx0 (sub_pos.mpr hx1))

theorem intervalIntegrable_upsε_midL {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (upsilonIntegrand ε) volume (ε / 2) ε := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have hhalfε : ε / 2 ≤ ε := by linarith
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 3)))
      volume 0 (ε / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left ε
  have e0 : ε - 0 = ε := sub_zero ε
  have e1 : ε - ε / 2 = ε / 2 := by ring
  rw [e0, e1] at hshift
  have hmul := hshift.symm.mul_continuousOn (cont_weight_mid hε hε1)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc (ε / 2) ε := by rwa [uIoc_of_le hhalfε] at hx
  have habs : |x - ε| = ε - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxI.2), neg_sub]
  simp only [upsilonIntegrand, habs]

theorem cont_weight_midR {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (fun x : ℝ => (x * (1 - x)) ^ (-((1 : ℝ) / 2)))
      (uIcc ε ((1 + ε) / 2)) := by
  have hmid : ε ≤ (1 + ε) / 2 := by linarith
  apply ContinuousOn.rpow_const
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro x hx
    refine Or.inl ?_
    rw [uIcc_of_le hmid] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 (by linarith)
    exact ne_of_gt (mul_pos hx0 (sub_pos.mpr hx1))

theorem intervalIntegrable_upsε_midR {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (upsilonIntegrand ε) volume ε ((1 + ε) / 2) := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have hmid : ε ≤ (1 + ε) / 2 := by linarith
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 3)))
      volume 0 ((1 - ε) / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_right ε
  have e0 : (0 : ℝ) + ε = ε := zero_add ε
  have e1 : (1 - ε) / 2 + ε = (1 + ε) / 2 := by ring
  rw [e0, e1] at hshift
  have hmul := hshift.mul_continuousOn (cont_weight_midR hε hε1)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc ε ((1 + ε) / 2) := by rwa [uIoc_of_le hmid] at hx
  have habs : |x - ε| = x - ε := abs_of_nonneg (sub_nonneg.mpr (le_of_lt hxI.1))
  simp only [upsilonIntegrand, habs]

theorem cont_abs_cbrt_right {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn
      (fun x : ℝ => |x - ε| ^ (-((1 : ℝ) / 3)) * x ^ (-((1 : ℝ) / 2)))
      (uIcc ((1 + ε) / 2) 1) := by
  have hmid1 : (1 + ε) / 2 ≤ 1 := by linarith
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const
    · exact ContinuousOn.abs (continuousOn_id.sub continuousOn_const)
    · intro x hx
      refine Or.inl ?_
      rw [uIcc_of_le hmid1] at hx
      have hpos : (0 : ℝ) < (1 - ε) / 2 :=
        div_pos (sub_pos.mpr hε1) (by norm_num)
      exact ne_of_gt (lt_of_lt_of_le hpos (abs_sub_eps_right hε hε1 hx.1).2)
  · apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    refine Or.inl ?_
    rw [uIcc_of_le hmid1] at hx
    exact ne_of_gt (lt_of_lt_of_le (by
      have : (0 : ℝ) < (1 + ε) / 2 := by positivity
      exact this) hx.1)

theorem intervalIntegrable_upsε_right {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (upsilonIntegrand ε) volume ((1 + ε) / 2) 1 := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have hmid1 : (1 + ε) / 2 ≤ 1 := by linarith
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 ((1 - ε) / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left 1
  have e0 : (1 : ℝ) - 0 = 1 := sub_zero _
  have e1 : (1 : ℝ) - (1 - ε) / 2 = (1 + ε) / 2 := by ring
  rw [e0, e1] at hshift
  have hmul := hshift.symm.mul_continuousOn (cont_abs_cbrt_right hε hε1)
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc ((1 + ε) / 2) 1 := by rwa [uIoc_of_le hmid1] at hx
  have hx0 : 0 < x := lt_trans (by positivity : (0 : ℝ) < (1 + ε) / 2) hxI.1
  rcases lt_or_eq_of_le hxI.2 with hx1 | hx1
  · have h1 : 0 < 1 - x := by linarith
    have hprod : (x * (1 - x)) ^ (-((1 : ℝ) / 2)) =
        x ^ (-((1 : ℝ) / 2)) * (1 - x) ^ (-((1 : ℝ) / 2)) :=
      mul_rpow (le_of_lt hx0) (le_of_lt h1)
    -- `hshift` is `(1-x)^{-1/2} * (|x-ε|^{-1/3} x^{-1/2})`.
    simp only [upsilonIntegrand, hprod]
    ring
  · have hz : (0 : ℝ) ^ (-((1 : ℝ) / 2)) = 0 := Real.zero_rpow (by norm_num)
    have hups : upsilonIntegrand ε 1 = 0 := by
      simp only [upsilonIntegrand]
      rw [sub_self, mul_zero, hz, mul_zero]
    simp only [hx1, sub_self, hz, hups, zero_mul]

theorem intervalIntegrable_upsε {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (upsilonIntegrand ε) volume 0 1 :=
  ((intervalIntegrable_upsε_left hε hεw).trans
      (intervalIntegrable_upsε_midL hε hεw)).trans
    ((intervalIntegrable_upsε_midR hε hεw).trans
      (intervalIntegrable_upsε_right hε hεw))

/-! ## Scale identity and `Υ(0) − Υ(ε)` -/

theorem mul_one_div {ε : ℝ} (hε : 0 < ε) : ε * (1 / ε) = 1 := by
  rw [one_div, mul_inv_cancel₀ (ne_of_gt hε)]

theorem scale_integral {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ε * ∫ υ in (0 : ℝ)..(1 / ε), f (ε * υ) := by
  have hne : (ε : ℝ) ≠ 0 := ne_of_gt hε
  have h := intervalIntegral.integral_comp_mul_left (f := f) (c := ε) hne
    (a := (0 : ℝ)) (b := 1 / ε)
  simp only [mul_zero, smul_eq_mul] at h
  rw [mul_one_div hε] at h
  have : ε * (∫ υ in (0 : ℝ)..(1 / ε), f (ε * υ)) = ∫ x in (0 : ℝ)..1, f x := by
    rw [h, mul_inv_cancel_left₀ hne]
  exact this.symm

theorem intervalIntegrable_N_weight {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    IntervalIntegrable (fun υ : ℝ => Nfun υ * Mweight ε υ) volume 0 (1 / ε) :=
  ((intervalIntegrable_N_weight_left hε0 hε).trans
      (intervalIntegrable_N_weight_half hε0 hε)).trans
    ((intervalIntegrable_N_weight_mid hε0 hε).trans
      (intervalIntegrable_N_weight_tail hε0 hε))

theorem intervalIntegrable_ups0_scale {ε : ℝ} (_hε : 0 < ε) :
    IntervalIntegrable (fun υ : ℝ => upsilonIntegrand 0 (ε * υ)) volume 0 (1 / ε) := by
  have h := intervalIntegrable_ups0.comp_mul_left ε
  have e0 : (0 : ℝ) / ε = 0 := zero_div ε
  rwa [e0] at h

theorem intervalIntegrable_upsε_scale {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (fun υ : ℝ => upsilonIntegrand ε (ε * υ)) volume 0 (1 / ε) := by
  have h := (intervalIntegrable_upsε hε hεw).comp_mul_left ε
  have e0 : (0 : ℝ) / ε = 0 := zero_div ε
  rwa [e0] at h

/-- Pointwise scale kernel, including the two endpoints (Lean `0^r = 0`). -/
theorem kernel_scale {ε υ : ℝ} (hε : 0 < ε) (_hε1 : ε < 1)
    (hυ0 : 0 ≤ υ) (hυ : υ ≤ 1 / ε) :
    ε * (upsilonIntegrand 0 (ε * υ) - upsilonIntegrand ε (ε * υ)) =
      ε ^ ((1 : ℝ) / 6) * (Nfun υ * Mweight ε υ) := by
  rcases eq_or_lt_of_le hυ0 with h0 | h0
  · subst h0
    have hz : (0 : ℝ) ^ (-((1 : ℝ) / 2)) = 0 := Real.zero_rpow (by norm_num)
    have hz3 : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
    have hups0 : upsilonIntegrand 0 0 = 0 := by
      simp only [upsilonIntegrand]
      rw [sub_zero, abs_zero, sub_zero, mul_one, hz3, hz, mul_zero]
    have hupsε : upsilonIntegrand ε 0 = 0 := by
      simp only [upsilonIntegrand]
      rw [sub_zero, mul_one, hz, mul_zero]
    have hN : Nfun 0 = 0 := by
      simp only [Nfun, hz, hz3, zero_mul]
    simp [hups0, hupsε, hN]
  · rcases eq_or_lt_of_le hυ with h1 | h1
    · have hευ : ε * υ = 1 := by
        rw [h1, mul_one_div hε]
      have hz : (0 : ℝ) ^ (-((1 : ℝ) / 2)) = 0 := Real.zero_rpow (by norm_num)
      have hups0 : upsilonIntegrand 0 (ε * υ) = 0 := by
        simp only [upsilonIntegrand, hευ]
        rw [sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1), sub_self,
          mul_zero, hz, mul_zero]
      have hupsε : upsilonIntegrand ε (ε * υ) = 0 := by
        simp only [upsilonIntegrand, hευ]
        rw [sub_self, mul_zero, hz, mul_zero]
      have hW : Mweight ε υ = 0 := by
        simp only [Mweight, hευ, sub_self, hz]
      simp [hups0, hupsε, hW]
    · have hlt : ε * υ < 1 := by
        have hmul : ε * υ < ε * (1 / ε) := mul_lt_mul_of_pos_left h1 hε
        rwa [mul_one_div hε] at hmul
      have hk := kernel_subst hε h0 hlt
      calc ε * (upsilonIntegrand 0 (ε * υ) - upsilonIntegrand ε (ε * υ))
          = upsilonIntegrand 0 (ε * υ) * ε -
              upsilonIntegrand ε (ε * υ) * ε := by ring
        _ = ε ^ ((1 : ℝ) / 6) * Nfun υ * Mweight ε υ := hk
        _ = ε ^ ((1 : ℝ) / 6) * (Nfun υ * Mweight ε υ) := by ring

theorem Upsilon_diff_eq_M {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    Upsilon 0 - Upsilon ε = ε ^ ((1 : ℝ) / 6) * Mfun ε := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  simp only [Upsilon, Mfun]
  rw [scale_integral hε (upsilonIntegrand 0), scale_integral hε (upsilonIntegrand ε)]
  have ha := intervalIntegrable_ups0_scale hε
  have hb := intervalIntegrable_upsε_scale hε hεw
  have hsub :
      ε * (∫ υ in (0 : ℝ)..(1 / ε), upsilonIntegrand 0 (ε * υ)) -
        ε * (∫ υ in (0 : ℝ)..(1 / ε), upsilonIntegrand ε (ε * υ)) =
          ∫ υ in (0 : ℝ)..(1 / ε),
            ε * (upsilonIntegrand 0 (ε * υ) - upsilonIntegrand ε (ε * υ)) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul]
  rw [hsub]
  have hcongr :
      (∫ υ in (0 : ℝ)..(1 / ε),
          ε * (upsilonIntegrand 0 (ε * υ) - upsilonIntegrand ε (ε * υ))) =
        ∫ υ in (0 : ℝ)..(1 / ε),
          ε ^ ((1 : ℝ) / 6) * (Nfun υ * Mweight ε υ) := by
    refine intervalIntegral.integral_congr ?_
    intro υ hυ
    have hI : υ ∈ Icc (0 : ℝ) (1 / ε) := by
      rwa [uIcc_of_le (by positivity)] at hυ
    exact kernel_scale hε hε1 hI.1 hI.2
  rw [hcongr, intervalIntegral.integral_const_mul]

end LeanEhpD3.CoareaIdent
