import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaChart
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaIdent
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.Geometric

/-!
# Remaining `φ → x` copies, `Gint = 2^{1/3} Υ`, and `Gint = Gof`.
-/

namespace LeanEhpD3.CoareaChart2

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.Coarea LeanEhpD3.CoareaChart LeanEhpD3.CoareaHead
open LeanEhpD3.CoareaIdent LeanEhpD3.DeltaPrime LeanEhpD3.DeltaRoute1
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ

/-! ## Images of `(φ_*, π)` -/

theorem phiStar_zero : phiStar 0 = Real.pi := by
  simp only [phiStar]
  rw [mul_zero, zero_sub, Real.arccos_neg_one]

theorem xChart_mem_Ioo_right {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hφ : φ ∈ Ioo (phiStar ε) Real.pi) :
    xChart φ ∈ Ioo 0 ε := by
  have hφm := phiStar_mem hε0 hε1
  have hltε : xChart φ < xChart (phiStar ε) :=
    xChart_strictAntiOn ⟨le_of_lt hφm.1, le_of_lt hφm.2⟩
      ⟨le_of_lt (lt_trans hφm.1 hφ.1), le_of_lt hφ.2⟩ hφ.1
  have hgt0 : xChart Real.pi < xChart φ :=
    xChart_strictAntiOn ⟨le_of_lt (lt_trans hφm.1 hφ.1), le_of_lt hφ.2⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
  rw [xChart_phiStar hε0.le hε1.le] at hltε
  rw [xChart_pi] at hgt0
  exact ⟨hgt0, hltε⟩

theorem xChart_image_Ioo_right {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    xChart '' Ioo (phiStar ε) Real.pi = Ioo 0 ε := by
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact xChart_mem_Ioo_right hε0 hε1 hφ
  · intro hy
    have hy1 : y < 1 := lt_trans hy.2 hε1
    refine ⟨phiStar y, ⟨phiStar_strictAnti (le_of_lt hy.1) hε1.le hy.2,
      (phiStar_mem hy.1 hy1).2⟩, xChart_phiStar (le_of_lt hy.1) (le_of_lt hy1)⟩

theorem xChart_image_Icc_right {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    xChart '' Icc (phiStar ε) Real.pi = Icc 0 ε := by
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hφm := phiStar_mem hε0 hε1
    have hleε : xChart φ ≤ ε := by
      have h := (xChart_strictAntiOn.antitoneOn)
        ⟨le_of_lt hφm.1, le_of_lt hφm.2⟩
        ⟨le_trans (le_of_lt hφm.1) hφ.1, hφ.2⟩ hφ.1
      rwa [xChart_phiStar hε0.le hε1.le] at h
    have hge0 : 0 ≤ xChart φ := by
      have h := (xChart_strictAntiOn.antitoneOn)
        ⟨le_trans (le_of_lt hφm.1) hφ.1, hφ.2⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hφ.2
      rwa [xChart_pi] at h
    exact ⟨hge0, hleε⟩
  · intro hy
    have hy1 : y ≤ 1 := le_trans hy.2 hε1.le
    refine ⟨phiStar y, ⟨phiStar_antitone hy.1 hε1.le hy.2,
      ?_⟩, xChart_phiStar hy.1 hy1⟩
    have : phiStar y ≤ phiStar 0 := phiStar_antitone le_rfl hy1 hy.1
    rwa [phiStar_zero] at this

/-! ## Midpoint of `[φ_*, π]` -/

noncomputable def phiMid (ε : ℝ) : ℝ := (phiStar ε + Real.pi) / 2

theorem phiMid_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    phiStar ε < phiMid ε ∧ phiMid ε < Real.pi := by
  have hφ := phiStar_mem hε0 hε1
  constructor
  · simp only [phiMid]; linarith [hφ.2]
  · simp only [phiMid]; linarith [hφ.2]

theorem xChart_gap_mid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    xChart (phiMid ε) < ε :=
  (xChart_mem_Ioo_right hε0 hε1 ⟨(phiMid_mem hε0 hε1).1, (phiMid_mem hε0 hε1).2⟩).2

/-! ## Integrability of `gintOf` on `[φ_*, π]` -/

theorem gintOf_continuousOn_far {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (gintOf ε) (Icc (phiMid ε) Real.pi) := by
  have hgap := xChart_gap_mid hε0 hε1
  have hφm := phiStar_mem hε0 hε1
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.mul
      (ContinuousOn.abs (continuous_xChart.continuousOn.sub continuousOn_const))
  · intro φ hφI
    refine Or.inl (mul_ne_zero (by norm_num) ?_)
    have hmid := phiMid_mem hε0 hε1
    have hmid0 : 0 ≤ phiMid ε := le_of_lt (lt_trans hφm.1 hmid.1)
    have hmidπ : phiMid ε ≤ Real.pi := le_of_lt hmid.2
    have hφ0 : 0 ≤ φ := le_trans hmid0 hφI.1
    have hanti : xChart φ ≤ xChart (phiMid ε) :=
      (xChart_strictAntiOn.antitoneOn)
        ⟨hmid0, hmidπ⟩ ⟨hφ0, hφI.2⟩ hφI.1
    have : xChart φ < ε := lt_of_le_of_lt hanti hgap
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt this))

theorem intervalIntegrable_gintOf_far {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntervalIntegrable (gintOf ε) volume (phiMid ε) Real.pi := by
  have h := gintOf_continuousOn_far hε0 hε1
  have hle : phiMid ε ≤ Real.pi := le_of_lt (phiMid_mem hε0 hε1).2
  rw [← uIcc_of_le hle] at h
  exact h.intervalIntegrable

theorem xChart_diff_mvt_right {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlt : phiStar ε < φ) (_hπ : φ ≤ Real.pi) :
    ∃ ξ ∈ Ioo (phiStar ε) φ,
      ε - xChart φ = (Real.sin ξ / 2) * (φ - phiStar ε) := by
  obtain ⟨ξ, hξ, hs⟩ :=
    exists_hasDerivAt_eq_slope xChart (fun t => -Real.sin t / 2) hlt
      continuous_xChart.continuousOn fun t _ => hasDerivAt_xChart t
  have hne : φ - phiStar ε ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have hdiv : (xChart φ - xChart (phiStar ε)) / (φ - phiStar ε) =
      -Real.sin ξ / 2 := hs.symm
  refine ⟨ξ, hξ, ?_⟩
  rw [xChart_phiStar hε0.le hε1.le] at hdiv
  have hmul := (eq_div_iff hne).mp hdiv.symm
  linarith [hmul]

theorem xChart_eps_sub_ge {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hφ : φ ∈ Ioc (phiStar ε) (phiMid ε)) :
    (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2) * (φ - phiStar ε) ≤
      ε - xChart φ := by
  have hφm := phiStar_mem hε0 hε1
  obtain ⟨ξ, hξ, heq⟩ :=
    xChart_diff_mvt_right hε0 hε1 hφ.1
      (le_trans hφ.2 (le_of_lt (phiMid_mem hε0 hε1).2))
  have hξI : ξ ∈ Icc (phiStar ε) (phiMid ε) :=
    ⟨le_of_lt hξ.1, le_trans (le_of_lt hξ.2) hφ.2⟩
  have hsin := sin_min_on (le_of_lt hφm.1)
    (le_of_lt (phiMid_mem hε0 hε1).2) hξI
  have hlen : 0 ≤ φ - phiStar ε := sub_nonneg.mpr (le_of_lt hφ.1)
  rw [heq]
  nlinarith [hsin, hlen]

theorem cStarR_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2 := by
  have hφ := phiStar_mem hε0 hε1
  have hm := phiMid_mem hε0 hε1
  have hs1 := sin_phiStar_pos hε0 hε1
  have hs2 : 0 < Real.sin (phiMid ε) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_trans hφ.1 hm.1) hm.2
  have : 0 < min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) := lt_min hs1 hs2
  positivity

theorem gintOf_le_rpow_right {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hφ : φ ∈ Icc (phiStar ε) (phiMid ε)) :
    gintOf ε φ ≤
      (4 * (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2)) ^
        (-((1 : ℝ) / 3)) *
        (φ - phiStar ε) ^ (-((1 : ℝ) / 3)) := by
  have hc := cStarR_pos hε0 hε1
  rcases eq_or_lt_of_le hφ.1 with hφe | hgt
  · have hz : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
    rw [← hφe, gintOf_eq_xChart, xChart_phiStar hε0.le hε1.le, sub_self,
      abs_zero, mul_zero, hz]
    rw [sub_self, hz, mul_zero]
  · have hI : φ ∈ Ioc (phiStar ε) (phiMid ε) := ⟨hgt, hφ.2⟩
    have hge := xChart_eps_sub_ge hε0 hε1 hI
    have hlen : 0 < φ - phiStar ε := sub_pos.mpr hgt
    have habs : |xChart φ - ε| = ε - xChart φ := by
      have : 0 < ε - xChart φ := lt_of_lt_of_le (mul_pos hc hlen) hge
      rw [abs_sub_comm]
      exact abs_of_pos this
    have hbase : 4 * (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2) *
        (φ - phiStar ε) ≤ 4 * |xChart φ - ε| := by
      rw [habs]; nlinarith [hge]
    have hnn : 0 < 4 * (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2) *
        (φ - phiStar ε) := by positivity
    have hr := Real.rpow_le_rpow_of_exponent_nonpos hnn hbase
      (by norm_num : -((1 : ℝ) / 3) ≤ 0)
    have hsplit :
        (4 * (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2) *
          (φ - phiStar ε)) ^ (-((1 : ℝ) / 3)) =
          (4 * (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2)) ^
            (-((1 : ℝ) / 3)) * (φ - phiStar ε) ^ (-((1 : ℝ) / 3)) :=
      mul_rpow (by positivity) hlen.le
    simp only [gintOf]
    have : (4 * |(1 + Real.cos φ) / 2 - ε|) ^ (-((1 : ℝ) / 3)) =
        (4 * |xChart φ - ε|) ^ (-((1 : ℝ) / 3)) := by
      simp only [xChart]
    rwa [this, ← hsplit]

theorem gintOf_continuousOn_Ioo_tipR {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (gintOf ε) (Ioo (phiStar ε) (phiMid ε)) := by
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.mul
      (ContinuousOn.abs (continuous_xChart.continuousOn.sub continuousOn_const))
  · intro φ hφ
    refine Or.inl (mul_ne_zero (by norm_num) ?_)
    have hmem : φ ∈ Ioo (phiStar ε) Real.pi :=
      ⟨hφ.1, lt_trans hφ.2 (phiMid_mem hε0 hε1).2⟩
    exact abs_ne_zero.mpr
      (sub_ne_zero.mpr (ne_of_lt (xChart_mem_Ioo_right hε0 hε1 hmem).2))

theorem intervalIntegrable_gintOf_tipR {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntervalIntegrable (gintOf ε) volume (phiStar ε) (phiMid ε) := by
  have hab : phiStar ε ≤ phiMid ε := le_of_lt (phiMid_mem hε0 hε1).1
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 3)))
      volume 0 (phiMid ε - phiStar ε) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_right (phiStar ε)
  have e0 : (0 : ℝ) + phiStar ε = phiStar ε := zero_add _
  have e1 : (phiMid ε - phiStar ε) + phiStar ε = phiMid ε := by ring
  rw [e0, e1] at hshift
  let C : ℝ :=
    (4 * (min (Real.sin (phiStar ε)) (Real.sin (phiMid ε)) / 2)) ^
      (-((1 : ℝ) / 3))
  have hmaj : IntervalIntegrable
      (fun φ : ℝ => C * (φ - phiStar ε) ^ (-((1 : ℝ) / 3)))
      volume (phiStar ε) (phiMid ε) :=
    hshift.const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hmaj ⊢
  have hmeas : AEStronglyMeasurable (gintOf ε)
      (volume.restrict (Ioo (phiStar ε) (phiMid ε))) :=
    (gintOf_continuousOn_Ioo_tipR hε0 hε1).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' hmaj hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφI
  have hI : φ ∈ Icc (phiStar ε) (phiMid ε) := ⟨le_of_lt hφI.1, le_of_lt hφI.2⟩
  have hle := gintOf_le_rpow_right hε0 hε1 hI
  have hnn : 0 ≤ gintOf ε φ := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

theorem intervalIntegrable_gintOf_right {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntervalIntegrable (gintOf ε) volume (phiStar ε) Real.pi :=
  (intervalIntegrable_gintOf_tipR hε0 hε1).trans
    (intervalIntegrable_gintOf_far hε0 hε1)

/-! ## Substitution on `[φ_*, π]` -/

theorem integral_gintOf_to_xDens_right {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    (∫ φ in (phiStar ε)..Real.pi, gintOf ε φ) =
      ∫ x in (ε : ℝ)..0, -xDens ε x := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have hφ := phiStar_mem hε hε1
  have hab : phiStar ε ≤ Real.pi := le_of_lt hφ.2
  have hf : ContinuousOn xChart (uIcc (phiStar ε) Real.pi) := by
    rw [uIcc_of_le hab]
    exact continuous_xChart.continuousOn
  have hff' : ∀ φ ∈ Ioo (min (phiStar ε) Real.pi) (max (phiStar ε) Real.pi),
      HasDerivWithinAt xChart (-Real.sin φ / 2) (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_xChart φ
  have hg_cont : ContinuousOn (fun x => -xDens ε x)
      (xChart '' Ioo (min (phiStar ε) Real.pi) (max (phiStar ε) Real.pi)) := by
    rw [min_eq_left hab, max_eq_right hab, xChart_image_Ioo_right hε hε1]
    exact (continuousOn_xDens_left hε1).neg
  have hg1 : IntegrableOn (fun x => -xDens ε x)
      (xChart '' uIcc (phiStar ε) Real.pi) := by
    rw [uIcc_of_le hab, xChart_image_Icc_right hε hε1]
    exact integrableOn_neg_xDens hε hεw le_rfl (le_of_lt hε1)
  have hg2 : IntegrableOn
      (fun φ => ((fun x => -xDens ε x) ∘ xChart) φ * (-Real.sin φ / 2))
      (uIcc (phiStar ε) Real.pi) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (intervalIntegrable_gintOf_right hε hε1).congr ?_
    have hIeq : Ι (phiStar ε) Real.pi = Ioc (phiStar ε) Real.pi := uIoc_of_le hab
    rw [hIeq]
    have hμ : volume.restrict (Ioc (phiStar ε) Real.pi) =
        volume.restrict (Ioo (phiStar ε) Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact gintOf_eq_jacobi (ε := ε) (lt_trans hφ.1 hφI.1) hφI.2
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong_ae :
      (∫ φ in (phiStar ε)..Real.pi,
          ((fun x => -xDens ε x) ∘ xChart) φ * (-Real.sin φ / 2)) =
        ∫ φ in (phiStar ε)..Real.pi, gintOf ε φ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (phiStar ε) Real.pi = Ioc (phiStar ε) Real.pi := uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    have hμ : volume.restrict (Ioc (phiStar ε) Real.pi) =
        volume.restrict (Ioo (phiStar ε) Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact (gintOf_eq_jacobi (lt_trans hφ.1 hφI.1) hφI.2).symm
  rw [← hcong_ae, hsub, xChart_phiStar hε.le hε1.le, xChart_pi]

/-! ## Glue on `[0, π]` and reflection -/

theorem integral_gintOf_zero_pi {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    (∫ φ in (0 : ℝ)..Real.pi, gintOf ε φ) =
      ∫ x in (0 : ℝ)..1, xDens ε x := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have hφ := phiStar_mem hε hε1
  have h0 : IntervalIntegrable (gintOf ε) volume 0 (phiStar ε) :=
    intervalIntegrable_gintOf_left hε hε1
  have h1 : IntervalIntegrable (gintOf ε) volume (phiStar ε) Real.pi :=
    intervalIntegrable_gintOf_right hε hε1
  have hx0 : IntervalIntegrable (xDens ε) volume 0 ε :=
    (intervalIntegrable_xDens hε hεw).mono (by
      rw [uIcc_of_le (le_of_lt hε), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc le_rfl (le_of_lt hε1)) le_rfl
  have hx1 : IntervalIntegrable (xDens ε) volume ε 1 :=
    (intervalIntegrable_xDens hε hεw).mono (by
      rw [uIcc_of_le (le_of_lt hε1), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc (le_of_lt hε) le_rfl) le_rfl
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals h0 h1).symm
  rw [hsplit, integral_gintOf_to_xDens_left hε hεw,
    integral_gintOf_to_xDens_right hε hεw]
  have hL : (∫ x in (1 : ℝ)..ε, -xDens ε x) = ∫ x in (ε : ℝ)..1, xDens ε x := by
    rw [intervalIntegral.integral_symm]
    simp
  have hR : (∫ x in (ε : ℝ)..0, -xDens ε x) = ∫ x in (0 : ℝ)..ε, xDens ε x := by
    rw [intervalIntegral.integral_symm]
    simp
  rw [hL, hR, add_comm, intervalIntegral.integral_add_adjacent_intervals hx0 hx1]

theorem gintOf_reflect (ε φ : ℝ) :
    gintOf ε (2 * Real.pi - φ) = gintOf ε φ := by
  simp only [gintOf, Real.cos_two_pi_sub]

theorem integral_gintOf_pi_two_pi {ε : ℝ} :
    (∫ φ in Real.pi..(2 * Real.pi), gintOf ε φ) =
      ∫ φ in (0 : ℝ)..Real.pi, gintOf ε φ := by
  have h := intervalIntegral.integral_comp_sub_left (gintOf ε) (2 * Real.pi)
    (a := Real.pi) (b := 2 * Real.pi)
  -- `∫_π^{2π} gintOf(2π−φ) = ∫_0^π gintOf`
  have h0 : 2 * Real.pi - 2 * Real.pi = 0 := by ring
  have h1 : 2 * Real.pi - Real.pi = Real.pi := by ring
  rw [h0, h1] at h
  have hcong :
      (∫ φ in Real.pi..(2 * Real.pi), gintOf ε (2 * Real.pi - φ)) =
        ∫ φ in Real.pi..(2 * Real.pi), gintOf ε φ :=
    intervalIntegral.integral_congr fun φ _ => gintOf_reflect ε φ
  rw [← hcong, h]

theorem intervalIntegrable_gintOf_zero_pi {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (gintOf ε) volume 0 Real.pi :=
  (intervalIntegrable_gintOf_left hε (lt_of_le_of_lt hεw (by norm_num))).trans
    (intervalIntegrable_gintOf_right hε (lt_of_le_of_lt hεw (by norm_num)))

theorem Gint_eq_two_xDens {p : RealNorm} (hpκ : 0 < p.κ) (hεw : p.ε ≤ 1 / 2) :
    Gint p = 2 * ∫ x in (0 : ℝ)..1, xDens p.ε x := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have hε1 : p.ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  rw [Gint_eq_integral_gintOf]
  have h0 := intervalIntegrable_gintOf_zero_pi hε hεw
  -- `∫_π^{2π}` integrable by reflection.
  have h1 : IntervalIntegrable (gintOf p.ε) volume Real.pi (2 * Real.pi) := by
    have hcomp := h0.comp_sub_left (2 * Real.pi)
    have e0 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have e1 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [e0, e1] at hcomp
    refine hcomp.symm.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ _; exact gintOf_reflect p.ε φ
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals h0 h1).symm
  rw [hsplit, integral_gintOf_pi_two_pi, integral_gintOf_zero_pi hε hεw]
  ring

theorem Gint_eq_two_cbrt_Upsilon {p : RealNorm} (hpκ : 0 < p.κ)
    (hεw : p.ε ≤ 1 / 2) :
    Gint p = (2 : ℝ) ^ ((1 : ℝ) / 3) * Upsilon p.ε := by
  rw [Gint_eq_two_xDens hpκ hεw]
  have hcongr :
      (∫ x in (0 : ℝ)..1, xDens p.ε x) =
        (4 : ℝ) ^ (-((1 : ℝ) / 3)) * Upsilon p.ε := by
    simp only [Upsilon]
    have hx := intervalIntegrable_xDens (p.eps_pos_of_kappa_pos hpκ) hεw
    have hu := intervalIntegrable_upsε (p.eps_pos_of_kappa_pos hpκ) hεw
    rw [intervalIntegral.integral_congr fun x _ => xDens_eq_four p.ε x,
      intervalIntegral.integral_const_mul]
  rw [hcongr, ← mul_assoc, two_mul_four_cbrt]

end LeanEhpD3.CoareaChart2
