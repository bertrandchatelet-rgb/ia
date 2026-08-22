import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.CoareaChart
import LeanEhpD3.CoareaChart2
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaJac
import LeanEhpD3.Geometric
import LeanEhpD3.LambdaQuad
import LeanEhpD3.TheoremZ
import LeanEhpD3.ZoneBound

/-!
# Jacobian integration `∫ Φ(z(φ)) dφ = 2 κ Iover`
-/

namespace LeanEhpD3.CoareaJacInt

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.CoareaChart LeanEhpD3.CoareaChart2 LeanEhpD3.CoareaHead
open LeanEhpD3.CoareaJac LeanEhpD3.Geometric
open LeanEhpD3.LambdaQuad LeanEhpD3.TheoremZ LeanEhpD3.ZoneBound

/-! ## Continuity helpers -/

theorem continuous_zPlusChart (p : RealNorm) : Continuous (zPlusChart p) :=
  (continuous_xChart.sub continuous_const).div_const _

theorem continuous_zMinusChart (p : RealNorm) : Continuous (zMinusChart p) :=
  (continuous_const.sub continuous_xChart).div_const _

theorem continuousOn_PhiB_Icc {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ContinuousOn PhiB (Icc a b) := by
  have hne : ∀ z ∈ Icc a b, z ≠ 0 := fun z hz => ne_of_gt (lt_of_lt_of_le ha hz.1)
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id hne)
  · exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun z hz => Or.inl (hne z hz))

theorem continuousOn_PhiA_Ioi : ContinuousOn PhiA (Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun z : ℝ => √3 * z ^ (-((1 : ℝ) / 2))) (Ioi 0) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun z hz => Or.inl (ne_of_gt hz))
  have h2 : ContinuousOn (fun _ : ℝ => (1 : ℝ) / 2) (Ioi 0) := continuousOn_const
  have h3 : ContinuousOn
      (fun z : ℝ => 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3)))
      (Ioi 0) :=
    continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun z hz => Or.inl (ne_of_gt hz))
  unfold PhiA
  exact (h1.add h2).sub h3

theorem continuousOn_PhiB_overPlus_Ioo (p : RealNorm) (hε : 0 < p.ε) :
    ContinuousOn (fun z => PhiB z / √(Pplus p.β₀ p.κ z))
      (Ioo ((3 : ℝ) / 4) (p.zPlus hε)) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuousOn_PhiB_Icc (by norm_num : (0 : ℝ) < 3 / 4)
      (le_of_lt p.zPlus_gt_three_quarters)).mono Ioo_subset_Icc_self
  · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.sqrt
  · intro z hz
    exact ne_of_gt (Real.sqrt_pos.mpr
      (Pplus_pos_lt_zPlus p hε (le_of_lt (lt_trans (by norm_num) hz.1)) hz.2))

theorem continuousOn_PhiB_overMinus_Ioo (p : RealNorm) :
    ContinuousOn (fun z => PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z))
      (Ioo ((3 : ℝ) / 4) p.zMinus) := by
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuousOn_PhiB_Icc (by norm_num : (0 : ℝ) < 3 / 4)
      (le_of_lt p.zMinus_gt_three_quarters)).mono Ioo_subset_Icc_self
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.sqrt
  · intro z hz
    exact ne_of_gt (Real.sqrt_pos.mpr
      (Pminus_pos_lt_zMinus p (le_of_lt (lt_trans (by norm_num) hz.1)) hz.2))

theorem continuousOn_PhiA_overPlus_Ioo (p : RealNorm) (hε : 0 < p.ε) :
    ContinuousOn (fun z => PhiA z / √(Pplus p.β₀ p.κ z))
      (Ioo (0 : ℝ) ((3 : ℝ) / 4)) := by
  have hPhi : ContinuousOn PhiA (Ioo (0 : ℝ) (3 / 4)) :=
    continuousOn_PhiA_Ioi.mono fun z hz => hz.1
  refine ContinuousOn.div hPhi ?_ ?_
  · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.sqrt
  · intro z hz
    exact ne_of_gt (Real.sqrt_pos.mpr
      (Pplus_pos_lt_zPlus p hε (le_of_lt hz.1)
        (lt_of_lt_of_le hz.2 (le_of_lt p.zPlus_gt_three_quarters))))

theorem continuousOn_PhiA_overMinus_Ioo (p : RealNorm) :
    ContinuousOn (fun z => PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z))
      (Ioo (0 : ℝ) ((3 : ℝ) / 4)) := by
  have hPhi : ContinuousOn PhiA (Ioo (0 : ℝ) (3 / 4)) :=
    continuousOn_PhiA_Ioi.mono fun z hz => hz.1
  refine ContinuousOn.div hPhi ?_ ?_
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.sqrt
  · intro z hz
    exact ne_of_gt (Real.sqrt_pos.mpr
      (Pminus_pos_lt_zMinus p (le_of_lt hz.1)
        (lt_of_lt_of_le hz.2 (le_of_lt p.zMinus_gt_three_quarters))))

/-! ## Range of the charts on the zone pieces -/

theorem zPlusChart_mem_Icc_B {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Icc (0 : ℝ) (phiAplus p)) :
    zPlusChart p φ ∈ Icc ((3 : ℝ) / 4) (p.zPlus hε) := by
  have hA := phiAplus_mem hε
  have h0π : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hAπ : phiAplus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨hφ.1, le_trans hφ.2 (le_of_lt hA.2)⟩
  have hanti := xChart_strictAntiOn.antitoneOn
  have hx0 : xChart φ ≤ xChart 0 := hanti h0π hφπ hφ.1
  have hxA : xChart (phiAplus p) ≤ xChart φ := hanti hφπ hAπ hφ.2
  rw [xChart_zero] at hx0
  rw [phiAplus, xChart_phiStar (le_of_lt (xAplus_pos hε)) (le_of_lt (xAplus_lt_one p))] at hxA
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · have hnum : (3 : ℝ) / 4 * p.κ ^ 2 ≤ xChart φ - p.ε := by
      simp only [xAplus] at hxA; linarith
    simpa [zPlusChart] using (le_div_iff₀ hκ2).mpr hnum
  · have hnum : xChart φ - p.ε ≤ 1 - p.ε := by linarith
    have := div_le_div_of_nonneg_right hnum (le_of_lt hκ2)
    simpa [zPlusChart, one_sub_eps_div_kappa_sq p hpκ hε] using this

theorem zPlusChart_mem_Ioo_B {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Ioo (0 : ℝ) (phiAplus p)) :
    zPlusChart p φ ∈ Ioo ((3 : ℝ) / 4) (p.zPlus hε) := by
  have hA := phiAplus_mem hε
  have h0π : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hAπ : phiAplus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨le_of_lt hφ.1, le_trans (le_of_lt hφ.2) (le_of_lt hA.2)⟩
  have hx0 : xChart φ < xChart 0 :=
    xChart_strictAntiOn h0π hφπ hφ.1
  have hxA : xChart (phiAplus p) < xChart φ :=
    xChart_strictAntiOn hφπ hAπ hφ.2
  rw [xChart_zero] at hx0
  rw [phiAplus, xChart_phiStar (le_of_lt (xAplus_pos hε)) (le_of_lt (xAplus_lt_one p))] at hxA
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · have hnum : (3 : ℝ) / 4 * p.κ ^ 2 < xChart φ - p.ε := by
      simp only [xAplus] at hxA; linarith
    simpa [zPlusChart] using (lt_div_iff₀ hκ2).mpr hnum
  · have hnum : xChart φ - p.ε < 1 - p.ε := by linarith
    have := div_lt_div_of_pos_right hnum hκ2
    simpa [zPlusChart, one_sub_eps_div_kappa_sq p hpκ hε] using this

theorem zPlusChart_mem_Icc_A {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Icc (phiAplus p) (phiStar p.ε)) :
    zPlusChart p φ ∈ Icc (0 : ℝ) ((3 : ℝ) / 4) := by
  have hA := phiAplus_mem hε
  have hε1 := eps_lt_one p
  have hφs := phiStar_mem hε hε1
  have hAπ : phiAplus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hsπ : phiStar p.ε ∈ Icc 0 Real.pi := ⟨le_of_lt hφs.1, le_of_lt hφs.2⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨le_trans (le_of_lt hA.1) hφ.1, le_trans hφ.2 (le_of_lt hφs.2)⟩
  have hxA : xChart φ ≤ xChart (phiAplus p) :=
    xChart_strictAntiOn.antitoneOn hAπ hφπ hφ.1
  have hxs : xChart (phiStar p.ε) ≤ xChart φ :=
    xChart_strictAntiOn.antitoneOn hφπ hsπ hφ.2
  rw [phiAplus, xChart_phiStar (le_of_lt (xAplus_pos hε)) (le_of_lt (xAplus_lt_one p))] at hxA
  rw [xChart_phiStar hε.le hε1.le] at hxs
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · exact div_nonneg (sub_nonneg.mpr hxs) (sq_nonneg _)
  · have hnum : xChart φ - p.ε ≤ (3 : ℝ) / 4 * p.κ ^ 2 := by
      simp only [xAplus] at hxA; linarith
    simpa [zPlusChart] using (div_le_iff₀ hκ2).mpr hnum

theorem zPlusChart_mem_Ioo_A {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Ioo (phiAplus p) (phiStar p.ε)) :
    zPlusChart p φ ∈ Ioo (0 : ℝ) ((3 : ℝ) / 4) := by
  have hA := phiAplus_mem hε
  have hε1 := eps_lt_one p
  have hφs := phiStar_mem hε hε1
  have hAπ : phiAplus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hsπ : phiStar p.ε ∈ Icc 0 Real.pi := ⟨le_of_lt hφs.1, le_of_lt hφs.2⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨le_trans (le_of_lt hA.1) (le_of_lt hφ.1),
      le_trans (le_of_lt hφ.2) (le_of_lt hφs.2)⟩
  have hxA : xChart φ < xChart (phiAplus p) :=
    xChart_strictAntiOn hAπ hφπ hφ.1
  have hxs : xChart (phiStar p.ε) < xChart φ :=
    xChart_strictAntiOn hφπ hsπ hφ.2
  rw [phiAplus, xChart_phiStar (le_of_lt (xAplus_pos hε)) (le_of_lt (xAplus_lt_one p))] at hxA
  rw [xChart_phiStar hε.le hε1.le] at hxs
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · exact div_pos (sub_pos.mpr hxs) hκ2
  · have hnum : xChart φ - p.ε < (3 : ℝ) / 4 * p.κ ^ 2 := by
      simp only [xAplus] at hxA; linarith
    simpa [zPlusChart] using (div_lt_iff₀ hκ2).mpr hnum

theorem zMinusChart_mem_Icc_A {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Icc (phiStar p.ε) (phiAminus p)) :
    zMinusChart p φ ∈ Icc (0 : ℝ) ((3 : ℝ) / 4) := by
  have hε1 := eps_lt_one p
  have hφs := phiStar_mem hε hε1
  have hA := phiAminus_mem hε
  have hsπ : phiStar p.ε ∈ Icc 0 Real.pi := ⟨le_of_lt hφs.1, le_of_lt hφs.2⟩
  have hAπ : phiAminus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨le_trans (le_of_lt hφs.1) hφ.1, le_trans hφ.2 (le_of_lt hA.2)⟩
  have hxs : xChart φ ≤ xChart (phiStar p.ε) :=
    xChart_strictAntiOn.antitoneOn hsπ hφπ hφ.1
  have hxA : xChart (phiAminus p) ≤ xChart φ :=
    xChart_strictAntiOn.antitoneOn hφπ hAπ hφ.2
  rw [xChart_phiStar hε.le hε1.le] at hxs
  rw [phiAminus, xChart_phiStar (le_of_lt (xAminus_pos hε)) (le_of_lt (xAminus_lt_one p))] at hxA
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · exact div_nonneg (sub_nonneg.mpr hxs) (sq_nonneg _)
  · have hnum : p.ε - xChart φ ≤ (3 : ℝ) / 4 * p.κ ^ 2 := by
      simp only [xAminus] at hxA; linarith
    simpa [zMinusChart] using (div_le_iff₀ hκ2).mpr hnum

theorem zMinusChart_mem_Ioo_A {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Ioo (phiStar p.ε) (phiAminus p)) :
    zMinusChart p φ ∈ Ioo (0 : ℝ) ((3 : ℝ) / 4) := by
  have hε1 := eps_lt_one p
  have hφs := phiStar_mem hε hε1
  have hA := phiAminus_mem hε
  have hsπ : phiStar p.ε ∈ Icc 0 Real.pi := ⟨le_of_lt hφs.1, le_of_lt hφs.2⟩
  have hAπ : phiAminus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨le_trans (le_of_lt hφs.1) (le_of_lt hφ.1),
      le_trans (le_of_lt hφ.2) (le_of_lt hA.2)⟩
  have hxs : xChart φ < xChart (phiStar p.ε) :=
    xChart_strictAntiOn hsπ hφπ hφ.1
  have hxA : xChart (phiAminus p) < xChart φ :=
    xChart_strictAntiOn hφπ hAπ hφ.2
  rw [xChart_phiStar hε.le hε1.le] at hxs
  rw [phiAminus, xChart_phiStar (le_of_lt (xAminus_pos hε)) (le_of_lt (xAminus_lt_one p))] at hxA
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · exact div_pos (sub_pos.mpr hxs) hκ2
  · have hnum : p.ε - xChart φ < (3 : ℝ) / 4 * p.κ ^ 2 := by
      simp only [xAminus] at hxA; linarith
    simpa [zMinusChart] using (div_lt_iff₀ hκ2).mpr hnum

theorem zMinusChart_mem_Icc_B {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Icc (phiAminus p) Real.pi) :
    zMinusChart p φ ∈ Icc ((3 : ℝ) / 4) p.zMinus := by
  have hA := phiAminus_mem hε
  have hAπ : phiAminus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hπI : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hφπ : φ ∈ Icc 0 Real.pi := ⟨le_trans (le_of_lt hA.1) hφ.1, hφ.2⟩
  have hxA : xChart φ ≤ xChart (phiAminus p) :=
    xChart_strictAntiOn.antitoneOn hAπ hφπ hφ.1
  have hxπ : xChart Real.pi ≤ xChart φ :=
    xChart_strictAntiOn.antitoneOn hφπ hπI hφ.2
  rw [phiAminus, xChart_phiStar (le_of_lt (xAminus_pos hε)) (le_of_lt (xAminus_lt_one p))] at hxA
  rw [xChart_pi] at hxπ
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · have hnum : (3 : ℝ) / 4 * p.κ ^ 2 ≤ p.ε - xChart φ := by
      simp only [xAminus] at hxA; linarith
    simpa [zMinusChart] using (le_div_iff₀ hκ2).mpr hnum
  · have hnum : p.ε - xChart φ ≤ p.ε := by linarith [hxπ]
    have := div_le_div_of_nonneg_right hnum (le_of_lt hκ2)
    simpa [zMinusChart, eps_div_kappa_sq p hpκ] using this

theorem zMinusChart_mem_Ioo_B {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Ioo (phiAminus p) Real.pi) :
    zMinusChart p φ ∈ Ioo ((3 : ℝ) / 4) p.zMinus := by
  have hA := phiAminus_mem hε
  have hAπ : phiAminus p ∈ Icc 0 Real.pi := ⟨le_of_lt hA.1, le_of_lt hA.2⟩
  have hπI : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hφπ : φ ∈ Icc 0 Real.pi :=
    ⟨le_trans (le_of_lt hA.1) (le_of_lt hφ.1), le_of_lt hφ.2⟩
  have hxA : xChart φ < xChart (phiAminus p) :=
    xChart_strictAntiOn hAπ hφπ hφ.1
  have hxπ : xChart Real.pi < xChart φ :=
    xChart_strictAntiOn hφπ hπI hφ.2
  rw [phiAminus, xChart_phiStar (le_of_lt (xAminus_pos hε)) (le_of_lt (xAminus_lt_one p))] at hxA
  rw [xChart_pi] at hxπ
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  constructor
  · have hnum : (3 : ℝ) / 4 * p.κ ^ 2 < p.ε - xChart φ := by
      simp only [xAminus] at hxA; linarith
    simpa [zMinusChart] using (lt_div_iff₀ hκ2).mpr hnum
  · have hnum : p.ε - xChart φ < p.ε := by linarith [hxπ]
    have := div_lt_div_of_pos_right hnum hκ2
    simpa [zMinusChart, eps_div_kappa_sq p hpκ] using this

/-! ## Integrability of `Φ_A ∘ z` near `φ_*` -/

theorem PhiA_le_sqrt_inv {z : ℝ} (hz : 0 ≤ z) :
    PhiA z ≤ √3 * z ^ (-((1 : ℝ) / 2)) + 1 / 2 := by
  simp only [PhiA]
  have hnn : 0 ≤ 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hz _)
  linarith

theorem sin_phiAplus_pos {p : RealNorm} (hε : 0 < p.ε) :
    0 < Real.sin (phiAplus p) :=
  Real.sin_pos_of_pos_of_lt_pi (phiAplus_mem hε).1 (phiAplus_mem hε).2

theorem sin_phiAminus_pos {p : RealNorm} (hε : 0 < p.ε) :
    0 < Real.sin (phiAminus p) :=
  Real.sin_pos_of_pos_of_lt_pi (phiAminus_mem hε).1 (phiAminus_mem hε).2

theorem zPlusChart_ge_linear {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Ico (phiAplus p) (phiStar p.ε)) :
    (min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) / (2 * p.κ ^ 2)) *
        (phiStar p.ε - φ) ≤
      zPlusChart p φ := by
  have hε1 := eps_lt_one p
  have hφs := phiStar_mem hε hε1
  have hA := phiAplus_mem hε
  obtain ⟨ξ, hξ, heq⟩ :=
    xChart_diff_mvt hε hε1 (le_trans (le_of_lt hA.1) hφ.1) hφ.2
  have hξI : ξ ∈ Icc (phiAplus p) (phiStar p.ε) :=
    ⟨le_of_lt (lt_of_le_of_lt hφ.1 hξ.1), le_of_lt hξ.2⟩
  have hsin := sin_min_on (le_of_lt hA.1) (le_of_lt hφs.2) hξI
  have hlen : 0 ≤ phiStar p.ε - φ := sub_nonneg.mpr (le_of_lt hφ.2)
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  have hx : xChart φ - p.ε = (Real.sin ξ / 2) * (phiStar p.ε - φ) := heq
  have hnum : (min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) / 2) *
      (phiStar p.ε - φ) ≤ xChart φ - p.ε := by
    rw [hx]; nlinarith [hsin, hlen]
  have hL :
      (min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) / (2 * p.κ ^ 2)) *
          (phiStar p.ε - φ) =
        ((min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) / 2) *
          (phiStar p.ε - φ)) / p.κ ^ 2 := by
    field_simp [ne_of_gt hκ2]
  rw [hL, zPlusChart]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hκ2)

theorem zMinusChart_ge_linear {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) (hφ : φ ∈ Ioc (phiStar p.ε) (phiAminus p)) :
    (min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) / (2 * p.κ ^ 2)) *
        (φ - phiStar p.ε) ≤
      zMinusChart p φ := by
  have hε1 := eps_lt_one p
  have hφs := phiStar_mem hε hε1
  have hA := phiAminus_mem hε
  obtain ⟨ξ, hξ, heq⟩ :=
    xChart_diff_mvt_right hε hε1 hφ.1 (le_trans hφ.2 (le_of_lt hA.2))
  have hξI : ξ ∈ Icc (phiStar p.ε) (phiAminus p) :=
    ⟨le_of_lt hξ.1, le_of_lt (lt_of_lt_of_le hξ.2 hφ.2)⟩
  have hsin := sin_min_on (le_of_lt hφs.1) (le_of_lt hA.2) hξI
  have hlen : 0 ≤ φ - phiStar p.ε := sub_nonneg.mpr (le_of_lt hφ.1)
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  have hnum : (min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) / 2) *
      (φ - phiStar p.ε) ≤ p.ε - xChart φ := by
    nlinarith [heq, hsin, hlen]
  have hL :
      (min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) / (2 * p.κ ^ 2)) *
          (φ - phiStar p.ε) =
        ((min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) / 2) *
          (φ - phiStar p.ε)) / p.κ ^ 2 := by
    field_simp [ne_of_gt hκ2]
  rw [hL, zMinusChart]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hκ2)

/-! ## Integrability of `Φ_A ∘ z` on the zone-A arcs -/

theorem cStarPlus_pos {p : RealNorm} (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    0 < min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) / (2 * p.κ ^ 2) := by
  have hε1 := eps_lt_one p
  have : 0 < min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) :=
    lt_min (sin_phiAplus_pos hε) (sin_phiStar_pos hε hε1)
  positivity

theorem intervalIntegrable_PhiA_zPlus (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => PhiA (zPlusChart p φ))
      volume (phiAplus p) (phiStar p.ε) := by
  have hab : phiAplus p ≤ phiStar p.ε :=
    le_of_lt (phiAplus_lt_phiStar hpκ hε)
  let k : ℝ := min (Real.sin (phiAplus p)) (Real.sin (phiStar p.ε)) /
      (2 * p.κ ^ 2)
  have hk : 0 < k := cStarPlus_pos hpκ hε
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 (phiStar p.ε - phiAplus p) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_left (phiStar p.ε)
  have e0 : phiStar p.ε - 0 = phiStar p.ε := sub_zero _
  have e1 : phiStar p.ε - (phiStar p.ε - phiAplus p) = phiAplus p := by ring
  rw [e0, e1] at hshift
  let C : ℝ := √3 * k ^ (-((1 : ℝ) / 2))
  have hmaj : IntervalIntegrable
      (fun φ : ℝ => C * (phiStar p.ε - φ) ^ (-((1 : ℝ) / 2)) + 1 / 2)
      volume (phiAplus p) (phiStar p.ε) :=
    (hshift.symm.const_mul C).add
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 2)
          volume (phiAplus p) (phiStar p.ε))
  have hcont : ContinuousOn (fun φ => PhiA (zPlusChart p φ))
      (Ioo (phiAplus p) (phiStar p.ε)) :=
    continuousOn_PhiA_Ioi.comp (continuous_zPlusChart p).continuousOn
      fun φ hφ => (zPlusChart_mem_Ioo_A hpκ hε hφ).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hmaj ⊢
  have hmeas : AEStronglyMeasurable (fun φ => PhiA (zPlusChart p φ))
      (volume.restrict (Ioo (phiAplus p) (phiStar p.ε))) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' hmaj hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφI
  have hI : φ ∈ Ico (phiAplus p) (phiStar p.ε) := ⟨le_of_lt hφI.1, hφI.2⟩
  have hge := zPlusChart_ge_linear hpκ hε hI
  have hz0 : 0 < zPlusChart p φ := (zPlusChart_mem_Ioo_A hpκ hε hφI).1
  have hlenφ : 0 < phiStar p.ε - φ := sub_pos.mpr hφI.2
  have hbase : 0 < k * (phiStar p.ε - φ) := mul_pos hk hlenφ
  have hle0 := PhiA_le_sqrt_inv hz0.le
  have hrpow : (zPlusChart p φ) ^ (-((1 : ℝ) / 2)) ≤
      (k * (phiStar p.ε - φ)) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_nonpos hbase hge (by norm_num)
  have hsplit :
      (k * (phiStar p.ε - φ)) ^ (-((1 : ℝ) / 2)) =
        k ^ (-((1 : ℝ) / 2)) * (phiStar p.ε - φ) ^ (-((1 : ℝ) / 2)) :=
    mul_rpow (le_of_lt hk) hlenφ.le
  have hnn : 0 ≤ PhiA (zPlusChart p φ) :=
    PhiA_nonneg hz0.le (le_of_lt (zPlusChart_mem_Ioo_A hpκ hε hφI).2)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsq3 : 0 ≤ √3 := Real.sqrt_nonneg _
  calc
    PhiA (zPlusChart p φ)
        ≤ √3 * (zPlusChart p φ) ^ (-((1 : ℝ) / 2)) + 1 / 2 := hle0
    _ ≤ √3 * (k * (phiStar p.ε - φ)) ^ (-((1 : ℝ) / 2)) + 1 / 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hrpow hsq3) _
    _ = √3 * (k ^ (-((1 : ℝ) / 2)) * (phiStar p.ε - φ) ^ (-((1 : ℝ) / 2))) +
          1 / 2 := by rw [hsplit]
    _ = C * (phiStar p.ε - φ) ^ (-((1 : ℝ) / 2)) + 1 / 2 := by
        simp only [C]; ring

theorem cStarMinus_pos {p : RealNorm} (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    0 < min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) / (2 * p.κ ^ 2) := by
  have hε1 := eps_lt_one p
  have : 0 < min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) :=
    lt_min (sin_phiStar_pos hε hε1) (sin_phiAminus_pos hε)
  positivity

theorem intervalIntegrable_PhiA_zMinus (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => PhiA (zMinusChart p φ))
      volume (phiStar p.ε) (phiAminus p) := by
  have hab : phiStar p.ε ≤ phiAminus p :=
    le_of_lt (phiStar_lt_phiAminus hpκ hε)
  let k : ℝ := min (Real.sin (phiStar p.ε)) (Real.sin (phiAminus p)) /
      (2 * p.κ ^ 2)
  have hk : 0 < k := cStarMinus_pos hpκ hε
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 (phiAminus p - phiStar p.ε) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift := hr.comp_sub_right (phiStar p.ε)
  have e0 : (0 : ℝ) + phiStar p.ε = phiStar p.ε := zero_add _
  have e1 : (phiAminus p - phiStar p.ε) + phiStar p.ε = phiAminus p := by ring
  rw [e0, e1] at hshift
  let C : ℝ := √3 * k ^ (-((1 : ℝ) / 2))
  have hmaj : IntervalIntegrable
      (fun φ : ℝ => C * (φ - phiStar p.ε) ^ (-((1 : ℝ) / 2)) + 1 / 2)
      volume (phiStar p.ε) (phiAminus p) :=
    (hshift.const_mul C).add
      (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 2)
          volume (phiStar p.ε) (phiAminus p))
  have hcont : ContinuousOn (fun φ => PhiA (zMinusChart p φ))
      (Ioo (phiStar p.ε) (phiAminus p)) :=
    continuousOn_PhiA_Ioi.comp (continuous_zMinusChart p).continuousOn
      fun φ hφ => (zMinusChart_mem_Ioo_A hpκ hε hφ).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hmaj ⊢
  have hmeas : AEStronglyMeasurable (fun φ => PhiA (zMinusChart p φ))
      (volume.restrict (Ioo (phiStar p.ε) (phiAminus p))) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono' hmaj hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφI
  have hI : φ ∈ Ioc (phiStar p.ε) (phiAminus p) := ⟨hφI.1, le_of_lt hφI.2⟩
  have hge := zMinusChart_ge_linear hpκ hε hI
  have hz0 : 0 < zMinusChart p φ := (zMinusChart_mem_Ioo_A hpκ hε hφI).1
  have hlenφ : 0 < φ - phiStar p.ε := sub_pos.mpr hφI.1
  have hbase : 0 < k * (φ - phiStar p.ε) := mul_pos hk hlenφ
  have hle0 := PhiA_le_sqrt_inv hz0.le
  have hrpow : (zMinusChart p φ) ^ (-((1 : ℝ) / 2)) ≤
      (k * (φ - phiStar p.ε)) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_nonpos hbase hge (by norm_num)
  have hsplit :
      (k * (φ - phiStar p.ε)) ^ (-((1 : ℝ) / 2)) =
        k ^ (-((1 : ℝ) / 2)) * (φ - phiStar p.ε) ^ (-((1 : ℝ) / 2)) :=
    mul_rpow (le_of_lt hk) hlenφ.le
  have hnn : 0 ≤ PhiA (zMinusChart p φ) :=
    PhiA_nonneg hz0.le (le_of_lt (zMinusChart_mem_Ioo_A hpκ hε hφI).2)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hsq3 : 0 ≤ √3 := Real.sqrt_nonneg _
  calc
    PhiA (zMinusChart p φ)
        ≤ √3 * (zMinusChart p φ) ^ (-((1 : ℝ) / 2)) + 1 / 2 := hle0
    _ ≤ √3 * (k * (φ - phiStar p.ε)) ^ (-((1 : ℝ) / 2)) + 1 / 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hrpow hsq3) _
    _ = √3 * (k ^ (-((1 : ℝ) / 2)) * (φ - phiStar p.ε) ^ (-((1 : ℝ) / 2))) +
          1 / 2 := by rw [hsplit]
    _ = C * (φ - phiStar p.ε) ^ (-((1 : ℝ) / 2)) + 1 / 2 := by
        simp only [C]; ring

/-! ## Pointwise jacobian identities on the open arcs -/

noncomputable def gPlusB (p : RealNorm) (z : ℝ) : ℝ :=
  -(p.κ * (PhiB z / √(Pplus p.β₀ p.κ z)))

noncomputable def gPlusA (p : RealNorm) (z : ℝ) : ℝ :=
  -(p.κ * (PhiA z / √(Pplus p.β₀ p.κ z)))

noncomputable def gMinusA (p : RealNorm) (z : ℝ) : ℝ :=
  p.κ * (PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z))

noncomputable def gMinusB (p : RealNorm) (z : ℝ) : ℝ :=
  p.κ * (PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z))

theorem Phi_eq_gPlusB {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ) (hε : 0 < p.ε)
    (hφ : φ ∈ Ioo (0 : ℝ) (phiAplus p)) :
    Phi (zPlusChart p φ) =
      gPlusB p (zPlusChart p φ) * (-Real.sin φ / (2 * p.κ ^ 2)) := by
  have hz := zPlusChart_mem_Ioo_B hpκ hε hφ
  have hP : 0 < Pplus p.β₀ p.κ (zPlusChart p φ) :=
    Pplus_pos_lt_zPlus p hε (le_of_lt (lt_trans (by norm_num) hz.1)) hz.2
  have hπ : φ < Real.pi := lt_trans hφ.2 (phiAplus_mem hε).2
  have hfib := Phi_fiber_plus hpκ hφ.1 hπ hP
  have hPhi : Phi (zPlusChart p φ) = PhiB (zPlusChart p φ) := if_neg (not_le_of_gt hz.1)
  simp only [gPlusB, phiOverPlus] at hfib ⊢
  rw [hPhi] at hfib ⊢
  convert hfib using 1
  ring

theorem Phi_eq_gPlusA {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ) (hε : 0 < p.ε)
    (hφ : φ ∈ Ioo (phiAplus p) (phiStar p.ε)) :
    Phi (zPlusChart p φ) =
      gPlusA p (zPlusChart p φ) * (-Real.sin φ / (2 * p.κ ^ 2)) := by
  have hz := zPlusChart_mem_Ioo_A hpκ hε hφ
  have hP : 0 < Pplus p.β₀ p.κ (zPlusChart p φ) :=
    Pplus_pos_lt_zPlus p hε (le_of_lt hz.1)
      (lt_of_lt_of_le hz.2 (le_of_lt p.zPlus_gt_three_quarters))
  have hε1 := eps_lt_one p
  have hπ : φ < Real.pi := lt_trans hφ.2 (phiStar_mem hε hε1).2
  have hfib := Phi_fiber_plus hpκ (lt_trans (phiAplus_mem hε).1 hφ.1) hπ hP
  have hPhi : Phi (zPlusChart p φ) = PhiA (zPlusChart p φ) := if_pos (le_of_lt hz.2)
  simp only [gPlusA, phiOverPlus] at hfib ⊢
  rw [hPhi] at hfib ⊢
  convert hfib using 1
  ring

theorem Phi_eq_gMinusA {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ) (hε : 0 < p.ε)
    (hφ : φ ∈ Ioo (phiStar p.ε) (phiAminus p)) :
    Phi (zMinusChart p φ) =
      gMinusA p (zMinusChart p φ) * (Real.sin φ / (2 * p.κ ^ 2)) := by
  have hz := zMinusChart_mem_Ioo_A hpκ hε hφ
  have hP : 0 < TheoremZ.Pminus p.β₀ p.κ (zMinusChart p φ) :=
    Pminus_pos_lt_zMinus p (le_of_lt hz.1)
      (lt_of_lt_of_le hz.2 (le_of_lt p.zMinus_gt_three_quarters))
  have hε1 := eps_lt_one p
  have h0 : 0 < φ := lt_trans (phiStar_mem hε hε1).1 hφ.1
  have hπ : φ < Real.pi := lt_trans hφ.2 (phiAminus_mem hε).2
  have hfib := Phi_fiber_minus hpκ h0 hπ hP
  have hPhi : Phi (zMinusChart p φ) = PhiA (zMinusChart p φ) := if_pos (le_of_lt hz.2)
  simp only [gMinusA, phiOverMinus] at hfib ⊢
  rw [hPhi] at hfib ⊢
  exact hfib

theorem Phi_eq_gMinusB {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ) (hε : 0 < p.ε)
    (hφ : φ ∈ Ioo (phiAminus p) Real.pi) :
    Phi (zMinusChart p φ) =
      gMinusB p (zMinusChart p φ) * (Real.sin φ / (2 * p.κ ^ 2)) := by
  have hz := zMinusChart_mem_Ioo_B hpκ hε hφ
  have hP : 0 < TheoremZ.Pminus p.β₀ p.κ (zMinusChart p φ) :=
    Pminus_pos_lt_zMinus p (le_of_lt (lt_trans (by norm_num) hz.1)) hz.2
  have h0 : 0 < φ := lt_trans (phiAminus_mem hε).1 hφ.1
  have hfib := Phi_fiber_minus hpκ h0 hφ.2 hP
  have hPhi : Phi (zMinusChart p φ) = PhiB (zMinusChart p φ) := if_neg (not_le_of_gt hz.1)
  simp only [gMinusB, phiOverMinus] at hfib ⊢
  rw [hPhi] at hfib ⊢
  exact hfib

end LeanEhpD3.CoareaJacInt
