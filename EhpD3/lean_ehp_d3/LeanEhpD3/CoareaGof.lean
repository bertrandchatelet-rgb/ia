import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaChart
import LeanEhpD3.CoareaChart2
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaIdent
import LeanEhpD3.CoareaSubst
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ
import LeanEhpD3.ZoneBound

/-!
# `L0 = 2^{1/3} Υ(0)` and `Gint = Gof`
-/

namespace LeanEhpD3.CoareaGof

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.Coarea LeanEhpD3.CoareaChart LeanEhpD3.CoareaChart2
open LeanEhpD3.CoareaHead LeanEhpD3.CoareaIdent LeanEhpD3.CoareaSubst
open LeanEhpD3.DeltaPrime LeanEhpD3.DeltaRoute1
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ LeanEhpD3.ZoneBound

theorem xChart_eq_cos_sq (φ : ℝ) :
    xChart φ = Real.cos (φ / 2) ^ 2 := by
  have h2 : 2 * (φ / 2) = φ := by ring
  have hcos : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    rw [← h2, Real.cos_two_mul]; ring
  simp only [xChart, hcos]
  ring

theorem xChart_eq_sin_sq_half (φ : ℝ) :
    xChart φ = Real.sin ((Real.pi - φ) / 2) ^ 2 := by
  have : φ / 2 = Real.pi / 2 - (Real.pi - φ) / 2 := by ring
  rw [xChart_eq_cos_sq, this, Real.cos_pi_div_two_sub]

theorem xChart_ge_jordan {φ : ℝ} (hφ : φ ∈ Icc (Real.pi / 2) Real.pi) :
    (2 / Real.pi * ((Real.pi - φ) / 2)) ^ 2 ≤ xChart φ := by
  rw [xChart_eq_sin_sq_half]
  have ht0 : 0 ≤ (Real.pi - φ) / 2 := by linarith [hφ.2]
  have ht1 : (Real.pi - φ) / 2 ≤ Real.pi / 2 := by linarith [hφ.1]
  have hsin := Real.mul_le_sin ht0 ht1
  have hnn : 0 ≤ 2 / Real.pi * ((Real.pi - φ) / 2) := by positivity
  exact pow_le_pow_left₀ hnn hsin 2

theorem gintOf0_continuousOn_left :
    ContinuousOn (gintOf 0) (Icc 0 ((3 : ℝ) / 4 * Real.pi)) := by
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.mul
      (ContinuousOn.abs (continuous_xChart.continuousOn.sub continuousOn_const))
  · intro φ hφI
    refine Or.inl (mul_ne_zero (by norm_num) ?_)
    have hπ : (3 : ℝ) / 4 * Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hanti : xChart ((3 : ℝ) / 4 * Real.pi) ≤ xChart φ :=
      (xChart_strictAntiOn.antitoneOn)
        ⟨hφI.1, le_trans hφI.2 hπ⟩
        ⟨by positivity, hπ⟩ hφI.2
    have hx : 0 < xChart ((3 : ℝ) / 4 * Real.pi) := by
      have hmem : (3 : ℝ) / 4 * Real.pi ∈ Ioo 0 Real.pi :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      exact (xChart_in_unit hmem.1 hmem.2).1
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hx hanti)))

theorem intervalIntegrable_gintOf0_left :
    IntervalIntegrable (gintOf 0) volume 0 ((3 : ℝ) / 4 * Real.pi) := by
  have h := gintOf0_continuousOn_left
  have hle : (0 : ℝ) ≤ (3 : ℝ) / 4 * Real.pi := by positivity
  rw [← uIcc_of_le hle] at h
  exact h.intervalIntegrable

theorem gintOf0_le_tip {φ : ℝ} (hφ : φ ∈ Icc ((3 : ℝ) / 4 * Real.pi) Real.pi) :
    gintOf 0 φ ≤
      (4 * (1 / Real.pi) ^ 2) ^ (-((1 : ℝ) / 3)) *
        (Real.pi - φ) ^ (-((2 : ℝ) / 3)) := by
  have hI : φ ∈ Icc (Real.pi / 2) Real.pi :=
    ⟨le_trans (by linarith [Real.pi_pos]) hφ.1, hφ.2⟩
  have hge := xChart_ge_jordan hI
  have : 2 / Real.pi * ((Real.pi - φ) / 2) = (1 / Real.pi) * (Real.pi - φ) := by ring
  rw [this] at hge
  rcases eq_or_lt_of_le hφ.2 with hπ | hlt
  · have hz : (0 : ℝ) ^ (-((2 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
    have hz3 : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
    rw [hπ, gintOf_eq_xChart, xChart_pi, sub_zero, abs_zero, mul_zero, hz3,
      sub_self, hz, mul_zero]
  · have hlen : 0 < Real.pi - φ := sub_pos.mpr hlt
    have hx : 0 < xChart φ :=
      lt_of_lt_of_le (sq_pos_of_pos (by positivity)) hge
    have habs : |xChart φ - 0| = xChart φ := by
      rw [sub_zero, abs_of_pos hx]
    have hbase : 4 * (1 / Real.pi) ^ 2 * (Real.pi - φ) ^ 2 ≤ 4 * |xChart φ - 0| := by
      rw [habs]
      nlinarith [hge, sq_nonneg (Real.pi - φ)]
    have hnn : 0 < 4 * (1 / Real.pi) ^ 2 * (Real.pi - φ) ^ 2 := by positivity
    have hr := Real.rpow_le_rpow_of_exponent_nonpos hnn hbase
      (by norm_num : -((1 : ℝ) / 3) ≤ 0)
    have hsplit :
        (4 * (1 / Real.pi) ^ 2 * (Real.pi - φ) ^ 2) ^ (-((1 : ℝ) / 3)) =
          (4 * (1 / Real.pi) ^ 2) ^ (-((1 : ℝ) / 3)) *
            ((Real.pi - φ) ^ 2) ^ (-((1 : ℝ) / 3)) :=
      mul_rpow (by positivity) (sq_nonneg _)
    have hpow : ((Real.pi - φ) ^ 2) ^ (-((1 : ℝ) / 3)) =
        (Real.pi - φ) ^ (-((2 : ℝ) / 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlen.le]
      norm_num
    simp only [gintOf]
    have heq : (4 * |(1 + Real.cos φ) / 2 - 0|) ^ (-((1 : ℝ) / 3)) =
        (4 * |xChart φ - 0|) ^ (-((1 : ℝ) / 3)) := by
      simp only [xChart]
    rw [heq]
    exact hr.trans (by rw [hsplit, hpow])

theorem gintOf0_continuousOn_Ioo_tip :
    ContinuousOn (gintOf 0) (Ioo ((3 : ℝ) / 4 * Real.pi) Real.pi) := by
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.mul
      (ContinuousOn.abs (continuous_xChart.continuousOn.sub continuousOn_const))
  · intro φ hφ
    refine Or.inl (mul_ne_zero (by norm_num) ?_)
    have hmem : φ ∈ Ioo 0 Real.pi :=
      ⟨lt_trans (by positivity) hφ.1, hφ.2⟩
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (xChart_in_unit hmem.1 hmem.2).1))

theorem intervalIntegrable_gintOf0_tip :
    IntervalIntegrable (gintOf 0) volume ((3 : ℝ) / 4 * Real.pi) Real.pi := by
  have hab : (3 : ℝ) / 4 * Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((2 : ℝ) / 3)))
      volume 0 (Real.pi / 4) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  -- `π − φ` on `[3π/4, π]` is `[0, π/4]` reversed.
  have hshift := hr.comp_sub_left Real.pi
  have e0 : Real.pi - Real.pi / 4 = (3 : ℝ) / 4 * Real.pi := by ring
  have e1 : Real.pi - 0 = Real.pi := by ring
  rw [e0, e1] at hshift
  let C : ℝ := (4 * (1 / Real.pi) ^ 2) ^ (-((1 : ℝ) / 3))
  have hmaj : IntervalIntegrable
      (fun φ : ℝ => C * (Real.pi - φ) ^ (-((2 : ℝ) / 3)))
      volume ((3 : ℝ) / 4 * Real.pi) Real.pi :=
    hshift.symm.const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hmaj ⊢
  have hmeas : AEStronglyMeasurable (gintOf 0)
      (volume.restrict (Ioo ((3 : ℝ) / 4 * Real.pi) Real.pi)) :=
    gintOf0_continuousOn_Ioo_tip.aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' hmaj hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφI
  have hI : φ ∈ Icc ((3 : ℝ) / 4 * Real.pi) Real.pi :=
    ⟨le_of_lt hφI.1, le_of_lt hφI.2⟩
  have hle := gintOf0_le_tip hI
  have hnn : 0 ≤ gintOf 0 φ := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

theorem intervalIntegrable_gintOf0_zero_pi :
    IntervalIntegrable (gintOf 0) volume 0 Real.pi :=
  intervalIntegrable_gintOf0_left.trans intervalIntegrable_gintOf0_tip

theorem continuousOn_xDens0 : ContinuousOn (xDens 0) (Ioo 0 1) := by
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const
    · exact continuousOn_const.mul
        (ContinuousOn.abs (continuousOn_id.sub continuousOn_const))
    · intro x hx
      refine Or.inl (mul_ne_zero (by norm_num) ?_)
      exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hx.1))
  · apply ContinuousOn.rpow_const
    · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    · intro x hx
      exact Or.inl (ne_of_gt (mul_pos hx.1 (sub_pos.mpr hx.2)))

theorem intervalIntegrable_xDens0 :
    IntervalIntegrable (xDens 0) volume 0 1 := by
  have h := intervalIntegrable_ups0.const_mul ((4 : ℝ) ^ (-((1 : ℝ) / 3)))
  refine h.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x _
  exact (xDens_eq_four 0 x).symm

theorem integrableOn_neg_xDens0 :
    IntegrableOn (fun x => -xDens 0 x) (Icc (0 : ℝ) 1) :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (0 : ℝ) ≤ 1)).mp intervalIntegrable_xDens0).neg

theorem xChart_image_Ioo_zero :
    xChart '' Ioo 0 Real.pi = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact xChart_in_unit hφ.1 hφ.2
  · intro hy
    refine ⟨phiStar y, ⟨(phiStar_mem hy.1 hy.2).1, (phiStar_mem hy.1 hy.2).2⟩,
      xChart_phiStar (le_of_lt hy.1) (le_of_lt hy.2)⟩

theorem xChart_mem_Icc (φ : ℝ) : xChart φ ∈ Icc 0 1 := by
  have hcos : -1 ≤ Real.cos φ ∧ Real.cos φ ≤ 1 := ⟨neg_one_le_cos φ, cos_le_one φ⟩
  constructor
  · simp only [xChart]; linarith [hcos.1]
  · simp only [xChart]; linarith [hcos.2]

theorem phiStar_mem_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    phiStar y ∈ Icc 0 Real.pi := by
  have harg : -1 ≤ 2 * y - 1 ∧ 2 * y - 1 ≤ 1 := by constructor <;> linarith
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem xChart_image_Icc_zero :
    xChart '' Icc 0 Real.pi = Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨φ, _, rfl⟩
    exact xChart_mem_Icc φ
  · intro hy
    exact ⟨phiStar y, phiStar_mem_Icc hy.1 hy.2, xChart_phiStar hy.1 hy.2⟩

theorem integral_gintOf0_to_xDens :
    (∫ φ in (0 : ℝ)..Real.pi, gintOf 0 φ) = ∫ x in (1 : ℝ)..0, -xDens 0 x := by
  have hab : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hf : ContinuousOn xChart (uIcc (0 : ℝ) Real.pi) := by
    rw [uIcc_of_le hab]
    exact continuous_xChart.continuousOn
  have hff' : ∀ φ ∈ Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi),
      HasDerivWithinAt xChart (-Real.sin φ / 2) (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_xChart φ
  have hg_cont : ContinuousOn (fun x => -xDens 0 x)
      (xChart '' Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi)) := by
    rw [min_eq_left hab, max_eq_right hab, xChart_image_Ioo_zero]
    exact continuousOn_xDens0.neg
  have hg1 : IntegrableOn (fun x => -xDens 0 x)
      (xChart '' uIcc (0 : ℝ) Real.pi) := by
    rw [uIcc_of_le hab, xChart_image_Icc_zero]
    exact integrableOn_neg_xDens0
  have hg2 : IntegrableOn
      (fun φ => ((fun x => -xDens 0 x) ∘ xChart) φ * (-Real.sin φ / 2))
      (uIcc (0 : ℝ) Real.pi) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine intervalIntegrable_gintOf0_zero_pi.congr ?_
    have hIeq : Ι (0 : ℝ) Real.pi = Ioc 0 Real.pi := uIoc_of_le hab
    rw [hIeq]
    have hμ : volume.restrict (Ioc (0 : ℝ) Real.pi) =
        volume.restrict (Ioo (0 : ℝ) Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact gintOf_eq_jacobi hφI.1 hφI.2
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong_ae :
      (∫ φ in (0 : ℝ)..Real.pi,
          ((fun x => -xDens 0 x) ∘ xChart) φ * (-Real.sin φ / 2)) =
        ∫ φ in (0 : ℝ)..Real.pi, gintOf 0 φ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (0 : ℝ) Real.pi = Ioc 0 Real.pi := uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    have hμ : volume.restrict (Ioc (0 : ℝ) Real.pi) =
        volume.restrict (Ioo (0 : ℝ) Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact (gintOf_eq_jacobi hφI.1 hφI.2).symm
  rw [← hcong_ae, hsub, xChart_zero, xChart_pi]

theorem integral_gintOf0_zero_pi :
    (∫ φ in (0 : ℝ)..Real.pi, gintOf 0 φ) = ∫ x in (0 : ℝ)..1, xDens 0 x := by
  rw [integral_gintOf0_to_xDens, intervalIntegral.integral_symm]
  simp

theorem L0_eq_two_cbrt_Upsilon0 :
    L0 = (2 : ℝ) ^ ((1 : ℝ) / 3) * Upsilon 0 := by
  rw [L0_eq_Gint_trifolium]
  have hG : Gint trifolium = ∫ φ in (0 : ℝ)..(2 * Real.pi), gintOf 0 φ := by
    rw [Gint_eq_integral_gintOf]
    refine intervalIntegral.integral_congr ?_
    intro φ _; simp [gint_eq_gintOf, trifolium_eps]
  rw [hG]
  have h0 := intervalIntegrable_gintOf0_zero_pi
  have h1 : IntervalIntegrable (gintOf 0) volume Real.pi (2 * Real.pi) := by
    have hcomp := h0.comp_sub_left (2 * Real.pi)
    have e0 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have e1 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [e0, e1] at hcomp
    refine hcomp.symm.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ _; exact gintOf_reflect 0 φ
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals h0 h1).symm
  rw [hsplit, integral_gintOf_pi_two_pi, integral_gintOf0_zero_pi]
  have hcongr :
      (∫ x in (0 : ℝ)..1, xDens 0 x) =
        (4 : ℝ) ^ (-((1 : ℝ) / 3)) * Upsilon 0 := by
    simp only [Upsilon]
    rw [intervalIntegral.integral_congr fun x _ => xDens_eq_four 0 x,
      intervalIntegral.integral_const_mul]
  rw [← two_mul, hcongr, ← mul_assoc, two_mul_four_cbrt]

theorem Gint_eq_Gof {p : RealNorm} (hpκ : 0 < p.κ) (hεw : p.ε ≤ 1 / 5) :
    Gint p = Gof p.ε := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have hG := Gint_eq_two_cbrt_Upsilon hpκ hεw
  have hΥ := Upsilon_diff_eq_M hε hεw
  have hL0 := L0_eq_two_cbrt_Upsilon0
  have hsub : Upsilon p.ε = Upsilon 0 - p.ε ^ ((1 : ℝ) / 6) * Mfun p.ε := by
    linarith [hΥ]
  simp only [Gof, DeltaG]
  rw [hG, hL0, hsub]
  ring

end LeanEhpD3.CoareaGof

