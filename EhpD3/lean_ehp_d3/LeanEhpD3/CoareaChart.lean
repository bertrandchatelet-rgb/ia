import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaIdent
import LeanEhpD3.CoareaSubst
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Lemma 2: `Gint = 2^{1/3} Υ(ε)` via the `x`-chart, hence `Gint = Gof`.
-/

namespace LeanEhpD3.CoareaChart

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.Coarea LeanEhpD3.CoareaHead LeanEhpD3.CoareaIdent
open LeanEhpD3.CoareaSubst LeanEhpD3.DeltaPrime LeanEhpD3.DeltaRoute1
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ

/-! ## Inverse of `xChart` on `[0, π]` -/

theorem phiStar_strictAnti {x y : ℝ} (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x < y) :
    phiStar y < phiStar x :=
  Real.strictAntiOn_arccos
    ⟨(by linarith : -1 ≤ 2 * x - 1), (by linarith : 2 * x - 1 ≤ 1)⟩
    ⟨(by linarith : -1 ≤ 2 * y - 1), (by linarith : 2 * y - 1 ≤ 1)⟩ (by linarith)

theorem phiStar_antitone {x y : ℝ} (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    phiStar y ≤ phiStar x := by
  rcases lt_or_eq_of_le hxy with h | h
  · exact le_of_lt (phiStar_strictAnti hx0 hy1 h)
  · rw [h]

theorem xChart_strictAntiOn :
    StrictAntiOn xChart (Icc 0 Real.pi) := by
  intro x hx y hy hxy
  simp only [xChart]
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy]

theorem xChart_mem_Ioo {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hφ : φ ∈ Ioo 0 (phiStar ε)) :
    xChart φ ∈ Ioo ε 1 := by
  have hπ : phiStar ε < Real.pi := (phiStar_mem hε0 hε1).2
  have hlt1 : xChart φ < xChart 0 :=
    xChart_strictAntiOn ⟨le_rfl, Real.pi_pos.le⟩
      ⟨le_of_lt hφ.1, le_of_lt (lt_trans hφ.2 hπ)⟩ hφ.1
  have hgtε : xChart (phiStar ε) < xChart φ :=
    xChart_strictAntiOn ⟨le_of_lt hφ.1, le_of_lt (lt_trans hφ.2 hπ)⟩
      ⟨le_of_lt (phiStar_mem hε0 hε1).1, le_of_lt hπ⟩ hφ.2
  rw [xChart_zero] at hlt1
  rw [xChart_phiStar hε0.le hε1.le] at hgtε
  exact ⟨hgtε, hlt1⟩

theorem xChart_image_Ioo_left {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    xChart '' Ioo 0 (phiStar ε) = Ioo ε 1 := by
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact xChart_mem_Ioo hε0 hε1 hφ
  · intro hy
    refine ⟨phiStar y, ?_, xChart_phiStar (le_of_lt (lt_trans hε0 hy.1))
      (le_of_lt hy.2)⟩
    exact ⟨(phiStar_mem (lt_trans hε0 hy.1) hy.2).1,
      phiStar_strictAnti hε0.le hy.2.le hy.1⟩

theorem xChart_image_Icc_left {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    xChart '' Icc 0 (phiStar ε) = Icc ε 1 := by
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hπ : phiStar ε ≤ Real.pi := le_of_lt (phiStar_mem hε0 hε1).2
    have hle1 : xChart φ ≤ 1 := by
      have h := (xChart_strictAntiOn.antitoneOn)
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1, le_trans hφ.2 hπ⟩ hφ.1
      rwa [xChart_zero] at h
    have hge : ε ≤ xChart φ := by
      have h := (xChart_strictAntiOn.antitoneOn)
        ⟨hφ.1, le_trans hφ.2 hπ⟩
        ⟨le_of_lt (phiStar_mem hε0 hε1).1, hπ⟩ hφ.2
      rwa [xChart_phiStar hε0.le hε1.le] at h
    exact ⟨hge, hle1⟩
  · intro hy
    refine ⟨phiStar y, ⟨Real.arccos_nonneg _,
      phiStar_antitone hε0.le hy.2 hy.1⟩,
      xChart_phiStar (le_trans hε0.le hy.1) hy.2⟩

/-! ## Jacobian identity on `(0, π)` -/

theorem gintOf_eq_jacobi {ε φ : ℝ} (h0 : 0 < φ) (hπ : φ < Real.pi) :
    gintOf ε φ = (-xDens ε (xChart φ)) * (-Real.sin φ / 2) := by
  have hx := xChart_in_unit h0 hπ
  have hprod : 0 < xChart φ * (1 - xChart φ) :=
    mul_pos hx.1 (sub_pos.mpr hx.2)
  have hsin := sin_eq_two_sqrt (le_of_lt h0) (le_of_lt hπ)
  have hquot := xDens_eq_quot (ε := ε) hx.1 hx.2
  have hsqrt : 0 < √(xChart φ * (1 - xChart φ)) := Real.sqrt_pos.mpr hprod
  have hmul : (-xDens ε (xChart φ)) * (-Real.sin φ / 2) =
      xDens ε (xChart φ) * (Real.sin φ / 2) := by ring
  rw [hmul, hsin]
  have htwo : (2 * √(xChart φ * (1 - xChart φ))) / 2 =
      √(xChart φ * (1 - xChart φ)) := by ring
  rw [htwo, hquot, gintOf_eq_xChart]
  field_simp [ne_of_gt hsqrt]

/-! ## Continuity of `xDens` off `{0, ε, 1}` -/

theorem continuousOn_xDens_right {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (xDens ε) (Ioo ε 1) := by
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
      exact Or.inl (ne_of_gt (mul_pos (lt_trans hε hx.1) (sub_pos.mpr hx.2)))

theorem continuousOn_xDens_left {ε : ℝ} (hε1 : ε < 1) :
    ContinuousOn (xDens ε) (Ioo 0 ε) := by
  apply ContinuousOn.mul
  · apply ContinuousOn.rpow_const
    · exact continuousOn_const.mul
        (ContinuousOn.abs (continuousOn_id.sub continuousOn_const))
    · intro x hx
      refine Or.inl (mul_ne_zero (by norm_num) ?_)
      exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hx.2))
  · apply ContinuousOn.rpow_const
    · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
    · intro x hx
      exact Or.inl (ne_of_gt (mul_pos hx.1 (sub_pos.mpr (lt_trans hx.2 hε1))))

/-! ## Integrability of `xDens` from `Υ` -/

theorem intervalIntegrable_xDens {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    IntervalIntegrable (xDens ε) volume 0 1 := by
  have h := (intervalIntegrable_upsε hε hεw).const_mul ((4 : ℝ) ^ (-((1 : ℝ) / 3)))
  refine h.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x _
  exact (xDens_eq_four ε x).symm

theorem integrableOn_neg_xDens {ε a b : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    IntegrableOn (fun x => -xDens ε x) (Icc a b) := by
  have h01 := (intervalIntegrable_iff').mp (intervalIntegrable_xDens hε hεw)
  have hsub : Icc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb
  exact (h01.mono_set hsub).neg

/-! ## `gintOf` continuous on `[0, φ_*/2]` -/

theorem xChart_gap_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε < xChart (phiStar ε / 2) := by
  have hφ := phiStar_mem hε0 hε1
  have hhalf : 0 < phiStar ε / 2 := half_pos hφ.1
  have hlt : phiStar ε / 2 < phiStar ε := by linarith [hφ.1]
  exact (xChart_mem_Ioo hε0 hε1 ⟨hhalf, hlt⟩).1

theorem gintOf_continuousOn_left {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (gintOf ε) (Icc 0 (phiStar ε / 2)) := by
  have hgap := xChart_gap_half hε0 hε1
  have hφ := phiStar_mem hε0 hε1
  have hπ : phiStar ε / 2 ≤ Real.pi :=
    le_of_lt (lt_trans (half_lt_self hφ.1) hφ.2)
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.mul
      (ContinuousOn.abs (continuous_xChart.continuousOn.sub continuousOn_const))
  · intro φ hφI
    refine Or.inl (mul_ne_zero (by norm_num) ?_)
    have hanti : xChart (phiStar ε / 2) ≤ xChart φ :=
      (xChart_strictAntiOn.antitoneOn)
        ⟨hφI.1, le_trans hφI.2 hπ⟩
        ⟨(half_pos hφ.1).le, hπ⟩ hφI.2
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hgap hanti)))

theorem intervalIntegrable_gintOf_away {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntervalIntegrable (gintOf ε) volume 0 (phiStar ε / 2) := by
  have h := gintOf_continuousOn_left hε0 hε1
  have h0 : (0 : ℝ) ≤ phiStar ε / 2 := (half_pos (phiStar_mem hε0 hε1).1).le
  rw [← uIcc_of_le h0] at h
  exact h.intervalIntegrable

/-! ## MVT lower bound near `φ_*` -/

theorem sin_min_on {a b ξ : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hξ : ξ ∈ Icc a b) :
    min (Real.sin a) (Real.sin b) ≤ Real.sin ξ := by
  rcases le_or_lt ξ (Real.pi / 2) with hmid | hmid
  · have : Real.sin a ≤ Real.sin ξ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (le_trans (neg_nonpos.mpr (div_nonneg Real.pi_pos.le (by norm_num))) ha)
        hmid hξ.1
    exact (min_le_left _ _).trans this
  · have h1 : -(Real.pi / 2) ≤ Real.pi - b :=
      le_trans (neg_nonpos.mpr (div_nonneg Real.pi_pos.le (by norm_num)))
        (sub_nonneg.mpr hb)
    have h2 : Real.pi - ξ ≤ Real.pi / 2 := by nlinarith [hmid]
    have h3 : Real.pi - b ≤ Real.pi - ξ := by linarith [hξ.2]
    have hinc := Real.sin_le_sin_of_le_of_le_pi_div_two h1 h2 h3
    rw [Real.sin_pi_sub, Real.sin_pi_sub] at hinc
    exact (min_le_right _ _).trans hinc

theorem xChart_diff_mvt {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (_hφ : 0 ≤ φ) (hlt : φ < phiStar ε) :
    ∃ ξ ∈ Ioo φ (phiStar ε),
      xChart φ - ε = (Real.sin ξ / 2) * (phiStar ε - φ) := by
  obtain ⟨ξ, hξ, hs⟩ :=
    exists_hasDerivAt_eq_slope xChart (fun t => -Real.sin t / 2) hlt
      continuous_xChart.continuousOn fun t _ => hasDerivAt_xChart t
  have hne : phiStar ε - φ ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have hdiv : (xChart (phiStar ε) - xChart φ) / (phiStar ε - φ) =
      -Real.sin ξ / 2 := hs.symm
  refine ⟨ξ, hξ, ?_⟩
  rw [xChart_phiStar hε0.le hε1.le] at hdiv
  have hmul := (eq_div_iff hne).mp hdiv.symm
  -- ` -sin ξ / 2 * (φ_* - φ) = ε - xChart φ `
  linarith [hmul]

theorem xChart_sub_eps_ge {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hφ : φ ∈ Ico (phiStar ε / 2) (phiStar ε)) :
    (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2) * (phiStar ε - φ) ≤
      xChart φ - ε := by
  have hφm := phiStar_mem hε0 hε1
  obtain ⟨ξ, hξ, heq⟩ := xChart_diff_mvt hε0 hε1
    (le_trans (half_pos hφm.1).le hφ.1) hφ.2
  have hξI : ξ ∈ Icc (phiStar ε / 2) (phiStar ε) :=
    ⟨le_of_lt (lt_of_le_of_lt hφ.1 hξ.1), le_of_lt hξ.2⟩
  have hsin := sin_min_on (half_pos hφm.1).le (le_of_lt hφm.2) hξI
  have hlen : 0 ≤ phiStar ε - φ := sub_nonneg.mpr (le_of_lt hφ.2)
  rw [heq]
  nlinarith [hsin, hlen]

theorem sin_phiStar_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < Real.sin (phiStar ε) :=
  Real.sin_pos_of_pos_of_lt_pi (phiStar_mem hε0 hε1).1 (phiStar_mem hε0 hε1).2

theorem sin_half_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < Real.sin (phiStar ε / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos (phiStar_mem hε0 hε1).1)
    (lt_trans (half_lt_self (phiStar_mem hε0 hε1).1) (phiStar_mem hε0 hε1).2)

theorem cStar_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2 := by
  have : 0 < min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) :=
    lt_min (sin_half_pos hε0 hε1) (sin_phiStar_pos hε0 hε1)
  positivity

theorem gintOf_le_rpow {ε φ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hφ : φ ∈ Icc (phiStar ε / 2) (phiStar ε)) :
    gintOf ε φ ≤
      (4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2)) ^
        (-((1 : ℝ) / 3)) *
        (phiStar ε - φ) ^ (-((1 : ℝ) / 3)) := by
  have hc := cStar_pos hε0 hε1
  rcases eq_or_lt_of_le hφ.2 with hφe | hlt
  · -- endpoint: both sides vanish
    have hz : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
    rw [hφe, gintOf_eq_xChart, xChart_phiStar hε0.le hε1.le, sub_self,
      abs_zero, mul_zero, hz]
    rw [sub_self, hz, mul_zero]
  · have hI : φ ∈ Ico (phiStar ε / 2) (phiStar ε) := ⟨hφ.1, hlt⟩
    have hge := xChart_sub_eps_ge hε0 hε1 hI
    have hlen : 0 < phiStar ε - φ := sub_pos.mpr hlt
    have habs : |xChart φ - ε| = xChart φ - ε := by
      have : 0 < xChart φ - ε := lt_of_lt_of_le (mul_pos hc hlen) hge
      exact abs_of_pos this
    have hbase : 4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2) *
        (phiStar ε - φ) ≤ 4 * |xChart φ - ε| := by
      rw [habs]
      nlinarith [hge]
    have hnn : 0 < 4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2) *
        (phiStar ε - φ) := by positivity
    have hr : (4 * |xChart φ - ε|) ^ (-((1 : ℝ) / 3)) ≤
        (4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2) *
          (phiStar ε - φ)) ^ (-((1 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_exponent_nonpos hnn hbase (by norm_num)
    have hsplit :
        (4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2) *
          (phiStar ε - φ)) ^ (-((1 : ℝ) / 3)) =
          (4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2)) ^
            (-((1 : ℝ) / 3)) * (phiStar ε - φ) ^ (-((1 : ℝ) / 3)) :=
      mul_rpow (by positivity) hlen.le
    simp only [gintOf]
    -- `gintOf` unfolds to `| (1+cos)/2 − ε |`
    have : (4 * |(1 + Real.cos φ) / 2 - ε|) ^ (-((1 : ℝ) / 3)) =
        (4 * |xChart φ - ε|) ^ (-((1 : ℝ) / 3)) := by
      simp only [xChart]
    rwa [this, ← hsplit]

/-! ## Integrability of `gintOf` on `[φ_*/2, φ_*]` -/

theorem gintOf_continuousOn_Ioo_tip {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (gintOf ε) (Ioo (phiStar ε / 2) (phiStar ε)) := by
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.mul
      (ContinuousOn.abs (continuous_xChart.continuousOn.sub continuousOn_const))
  · intro φ hφ
    refine Or.inl (mul_ne_zero (by norm_num) ?_)
    have hmem : φ ∈ Ioo 0 (phiStar ε) :=
      ⟨lt_trans (half_pos (phiStar_mem hε0 hε1).1) hφ.1, hφ.2⟩
    exact abs_ne_zero.mpr
      (sub_ne_zero.mpr (ne_of_gt (xChart_mem_Ioo hε0 hε1 hmem).1))

theorem intervalIntegrable_gintOf_tip {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntervalIntegrable (gintOf ε) volume (phiStar ε / 2) (phiStar ε) := by
  have hφ := phiStar_mem hε0 hε1
  have hab : phiStar ε / 2 ≤ phiStar ε := by linarith [hφ.1]
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 3)))
      volume 0 (phiStar ε / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left (phiStar ε)
  have e0 : phiStar ε - 0 = phiStar ε := sub_zero _
  have e1 : phiStar ε - phiStar ε / 2 = phiStar ε / 2 := by ring
  rw [e0, e1] at hshift
  let C : ℝ :=
    (4 * (min (Real.sin (phiStar ε / 2)) (Real.sin (phiStar ε)) / 2)) ^
      (-((1 : ℝ) / 3))
  have hmaj : IntervalIntegrable
      (fun φ : ℝ => C * (phiStar ε - φ) ^ (-((1 : ℝ) / 3)))
      volume (phiStar ε / 2) (phiStar ε) :=
    hshift.symm.const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hmaj ⊢
  have hmeas : AEStronglyMeasurable (gintOf ε)
      (volume.restrict (Ioo (phiStar ε / 2) (phiStar ε))) :=
    (gintOf_continuousOn_Ioo_tip hε0 hε1).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' hmaj hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφI
  have hI : φ ∈ Icc (phiStar ε / 2) (phiStar ε) :=
    ⟨le_of_lt hφI.1, le_of_lt hφI.2⟩
  have hle := gintOf_le_rpow hε0 hε1 hI
  have hnn : 0 ≤ gintOf ε φ := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

theorem intervalIntegrable_gintOf_left {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntervalIntegrable (gintOf ε) volume 0 (phiStar ε) :=
  (intervalIntegrable_gintOf_away hε0 hε1).trans
    (intervalIntegrable_gintOf_tip hε0 hε1)

/-! ## Substitution on `[0, φ_*]` -/

theorem hasDerivWithinAt_xChart (φ : ℝ) :
    HasDerivWithinAt xChart (-Real.sin φ / 2) (Ioi φ) φ :=
  (hasDerivAt_xChart φ).hasDerivWithinAt

theorem integral_gintOf_to_xDens_left {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    (∫ φ in (0 : ℝ)..(phiStar ε), gintOf ε φ) =
      ∫ x in (1 : ℝ)..ε, -xDens ε x := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have hφ := phiStar_mem hε hε1
  have hab : (0 : ℝ) ≤ phiStar ε := le_of_lt hφ.1
  have hf : ContinuousOn xChart (uIcc (0 : ℝ) (phiStar ε)) := by
    rw [uIcc_of_le hab]
    exact continuous_xChart.continuousOn
  have hff' : ∀ φ ∈ Ioo (min (0 : ℝ) (phiStar ε)) (max (0 : ℝ) (phiStar ε)),
      HasDerivWithinAt xChart (-Real.sin φ / 2) (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_xChart φ
  have hg_cont : ContinuousOn (fun x => -xDens ε x)
      (xChart '' Ioo (min (0 : ℝ) (phiStar ε)) (max (0 : ℝ) (phiStar ε))) := by
    rw [min_eq_left hab, max_eq_right hab, xChart_image_Ioo_left hε hε1]
    exact (continuousOn_xDens_right hε).neg
  have hg1 : IntegrableOn (fun x => -xDens ε x)
      (xChart '' uIcc (0 : ℝ) (phiStar ε)) := by
    rw [uIcc_of_le hab, xChart_image_Icc_left hε hε1]
    exact integrableOn_neg_xDens hε hεw (le_of_lt hε) le_rfl
  have hg2 : IntegrableOn
      (fun φ => ((fun x => -xDens ε x) ∘ xChart) φ * (-Real.sin φ / 2))
      (uIcc (0 : ℝ) (phiStar ε)) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (intervalIntegrable_gintOf_left hε hε1).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ hφI
    have hI : φ ∈ Ioc (0 : ℝ) (phiStar ε) := by
      rwa [uIoc_of_le hab] at hφI
    have hπ : φ < Real.pi := lt_of_le_of_lt hI.2 hφ.2
    exact gintOf_eq_jacobi (ε := ε) hI.1 hπ
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong_ae :
      (∫ φ in (0 : ℝ)..(phiStar ε),
          ((fun x => -xDens ε x) ∘ xChart) φ * (-Real.sin φ / 2)) =
        ∫ φ in (0 : ℝ)..(phiStar ε), gintOf ε φ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (0 : ℝ) (phiStar ε) = Ioc 0 (phiStar ε) := uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro φ hφI
    exact (gintOf_eq_jacobi hφI.1 (lt_of_le_of_lt hφI.2 hφ.2)).symm
  rw [← hcong_ae, hsub, xChart_zero, xChart_phiStar hε.le hε1.le]

end LeanEhpD3.CoareaChart
