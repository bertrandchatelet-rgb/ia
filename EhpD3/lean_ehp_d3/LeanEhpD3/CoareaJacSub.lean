import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.CoareaChart
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaJac
import LeanEhpD3.CoareaJacInt
import LeanEhpD3.LambdaQuad
import LeanEhpD3.TheoremZ
import LeanEhpD3.ZoneBound

/-!
# Substitution pieces of the Theorem Z jacobian
-/

set_option linter.unnecessarySimpa false
namespace LeanEhpD3.CoareaJacSub

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.CoareaChart LeanEhpD3.CoareaHead
open LeanEhpD3.CoareaJac LeanEhpD3.CoareaJacInt
open LeanEhpD3.LambdaQuad LeanEhpD3.TheoremZ LeanEhpD3.ZoneBound

/-! ## Plus branch, zone B: `[0, φ_A⁺]` -/

theorem continuousOn_PhiB_zPlus_B (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    ContinuousOn (fun φ => PhiB (zPlusChart p φ))
      (Icc (0 : ℝ) (phiAplus p)) :=
  (continuousOn_PhiB_Icc (by norm_num : (0 : ℝ) < 3 / 4)
      (le_of_lt p.zPlus_gt_three_quarters)).comp
    (continuous_zPlusChart p).continuousOn
    fun φ hφ => zPlusChart_mem_Icc_B hpκ hε hφ

theorem intervalIntegrable_PhiB_zPlus_B (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => PhiB (zPlusChart p φ))
      volume 0 (phiAplus p) := by
  have hab : (0 : ℝ) ≤ phiAplus p := le_of_lt (phiAplus_mem hε).1
  have h := continuousOn_PhiB_zPlus_B p hpκ hε
  rw [← uIcc_of_le hab] at h
  exact h.intervalIntegrable

theorem Phi_eq_PhiB_zPlus_ae {p : RealNorm} (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    (fun φ => Phi (zPlusChart p φ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) (phiAplus p))]
      fun φ => PhiB (zPlusChart p φ) := by
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφ
  have hz := zPlusChart_mem_Ioo_B hpκ hε hφ
  simp [Phi, not_le.mpr hz.1]

theorem intervalIntegrable_Phi_zPlus_B (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zPlusChart p φ))
      volume 0 (phiAplus p) := by
  have hab : (0 : ℝ) ≤ phiAplus p := le_of_lt (phiAplus_mem hε).1
  refine (intervalIntegrable_PhiB_zPlus_B p hpκ hε).congr ?_
  have hIeq : Ι (0 : ℝ) (phiAplus p) = Ioc 0 (phiAplus p) := uIoc_of_le hab
  rw [hIeq]
  have hμ : volume.restrict (Ioc (0 : ℝ) (phiAplus p)) =
      volume.restrict (Ioo (0 : ℝ) (phiAplus p)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hμ]
  exact (Phi_eq_PhiB_zPlus_ae hpκ hε).symm

theorem integral_Phi_plusB (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    (∫ φ in (0 : ℝ)..(phiAplus p), Phi (zPlusChart p φ)) =
      p.κ * IBplus p hε := by
  have hab : (0 : ℝ) ≤ phiAplus p := le_of_lt (phiAplus_mem hε).1
  have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
  have hf : ContinuousOn (zPlusChart p) (uIcc (0 : ℝ) (phiAplus p)) :=
    (continuous_zPlusChart p).continuousOn
  have hff' : ∀ φ ∈ Ioo (min (0 : ℝ) (phiAplus p)) (max (0 : ℝ) (phiAplus p)),
      HasDerivWithinAt (zPlusChart p) (-Real.sin φ / (2 * p.κ ^ 2))
        (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_zPlusChart p hpκ φ
  have hg_cont : ContinuousOn (gPlusB p)
      (zPlusChart p '' Ioo (min (0 : ℝ) (phiAplus p)) (max (0 : ℝ) (phiAplus p))) := by
    rw [min_eq_left hab, max_eq_right hab]
    have h : ContinuousOn (gPlusB p)
        (Ioo ((3 : ℝ) / 4) (p.zPlus hε)) := by
      simpa [gPlusB] using
        (ContinuousOn.mul
          (continuousOn_const : ContinuousOn (fun _ : ℝ => -p.κ) _)
          (continuousOn_PhiB_overPlus_Ioo p hε))
    refine h.mono ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zPlusChart_mem_Ioo_B hpκ hε hφ
  have hg1 : IntegrableOn (gPlusB p)
      (zPlusChart p '' uIcc (0 : ℝ) (phiAplus p)) := by
    rw [uIcc_of_le hab]
    have hI : IntegrableOn (gPlusB p) (Icc ((3 : ℝ) / 4) (p.zPlus hε)) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      simpa [gPlusB] using
        (intervalIntegrable_PhiB_overPlus p hε).const_mul (-p.κ)
    refine hI.mono_set ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zPlusChart_mem_Icc_B hpκ hε hφ
  have hg2 : IntegrableOn
      (fun φ => (gPlusB p ∘ zPlusChart p) φ * (-Real.sin φ / (2 * p.κ ^ 2)))
      (uIcc (0 : ℝ) (phiAplus p)) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (intervalIntegrable_Phi_zPlus_B p hpκ hε).congr ?_
    have hIeq : Ι (0 : ℝ) (phiAplus p) = Ioc 0 (phiAplus p) := uIoc_of_le hab
    rw [hIeq]
    have hμ : volume.restrict (Ioc (0 : ℝ) (phiAplus p)) =
        volume.restrict (Ioo (0 : ℝ) (phiAplus p)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact Phi_eq_gPlusB hpκ hε hφI
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong :
      (∫ φ in (0 : ℝ)..(phiAplus p),
          (gPlusB p ∘ zPlusChart p) φ * (-Real.sin φ / (2 * p.κ ^ 2))) =
        ∫ φ in (0 : ℝ)..(phiAplus p), Phi (zPlusChart p φ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (0 : ℝ) (phiAplus p) = Ioc 0 (phiAplus p) := uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    have hμ : volume.restrict (Ioc (0 : ℝ) (phiAplus p)) =
        volume.restrict (Ioo (0 : ℝ) (phiAplus p)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact (Phi_eq_gPlusB hpκ hε hφI).symm
  have hz0 := zPlusChart_zero p hpκ hε
  have hzA := zPlusChart_phiAplus p hpκ hε
  have hIB := IBplus_eq_over p hε
  have hP := intervalIntegrable_PhiB_overPlus p hε
  rw [← hcong, hsub, hz0, hzA]
  have hmul :
      (∫ z in (p.zPlus hε)..((3 : ℝ) / 4), gPlusB p z) =
        (-p.κ) * ∫ z in (p.zPlus hε)..((3 : ℝ) / 4),
          PhiB z / √(Pplus p.β₀ p.κ z) := by
    simpa [gPlusB] using
      intervalIntegral.integral_const_mul (-p.κ)
        (fun z => PhiB z / √(Pplus p.β₀ p.κ z))
  rw [hmul, intervalIntegral.integral_symm, hIB]
  ring

/-! ## Plus branch, zone A: `[φ_A⁺, φ_*]` -/

theorem intervalIntegrable_Phi_zPlus_A (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zPlusChart p φ))
      volume (phiAplus p) (phiStar p.ε) := by
  refine (intervalIntegrable_PhiA_zPlus p hpκ hε).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro φ hφI
  have hab : phiAplus p ≤ phiStar p.ε :=
    le_of_lt (phiAplus_lt_phiStar hpκ hε)
  have hI : φ ∈ Ioc (phiAplus p) (phiStar p.ε) := by
    rwa [uIoc_of_le hab] at hφI
  have hz := zPlusChart_mem_Icc_A hpκ hε ⟨le_of_lt hI.1, hI.2⟩
  simp [Phi, hz.2]

theorem integral_Phi_plusA (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    (∫ φ in (phiAplus p)..(phiStar p.ε), Phi (zPlusChart p φ)) =
      p.κ * ∫ z in (0 : ℝ)..((3 : ℝ) / 4),
        PhiA z / √(Pplus p.β₀ p.κ z) := by
  have hab : phiAplus p ≤ phiStar p.ε :=
    le_of_lt (phiAplus_lt_phiStar hpκ hε)
  have hf : ContinuousOn (zPlusChart p) (uIcc (phiAplus p) (phiStar p.ε)) :=
    (continuous_zPlusChart p).continuousOn
  have hff' : ∀ φ ∈ Ioo (min (phiAplus p) (phiStar p.ε))
      (max (phiAplus p) (phiStar p.ε)),
      HasDerivWithinAt (zPlusChart p) (-Real.sin φ / (2 * p.κ ^ 2))
        (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_zPlusChart p hpκ φ
  have hg_cont : ContinuousOn (gPlusA p)
      (zPlusChart p '' Ioo (min (phiAplus p) (phiStar p.ε))
        (max (phiAplus p) (phiStar p.ε))) := by
    rw [min_eq_left hab, max_eq_right hab]
    have h : ContinuousOn (gPlusA p) (Ioo (0 : ℝ) ((3 : ℝ) / 4)) := by
      simpa [gPlusA] using
        (ContinuousOn.mul
          (continuousOn_const : ContinuousOn (fun _ : ℝ => -p.κ) _)
          (continuousOn_PhiA_overPlus_Ioo p hε))
    refine h.mono ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zPlusChart_mem_Ioo_A hpκ hε hφ
  have hg1 : IntegrableOn (gPlusA p)
      (zPlusChart p '' uIcc (phiAplus p) (phiStar p.ε)) := by
    rw [uIcc_of_le hab]
    have hI : IntegrableOn (gPlusA p) (Icc (0 : ℝ) (3 / 4)) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le
        (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      simpa [gPlusA] using
        (intervalIntegrable_PhiA_overPlus p hε).const_mul (-p.κ)
    refine hI.mono_set ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zPlusChart_mem_Icc_A hpκ hε hφ
  have hg2 : IntegrableOn
      (fun φ => (gPlusA p ∘ zPlusChart p) φ * (-Real.sin φ / (2 * p.κ ^ 2)))
      (uIcc (phiAplus p) (phiStar p.ε)) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (intervalIntegrable_Phi_zPlus_A p hpκ hε).congr ?_
    have hIeq : Ι (phiAplus p) (phiStar p.ε) = Ioc (phiAplus p) (phiStar p.ε) :=
      uIoc_of_le hab
    rw [hIeq]
    have hμ : volume.restrict (Ioc (phiAplus p) (phiStar p.ε)) =
        volume.restrict (Ioo (phiAplus p) (phiStar p.ε)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact Phi_eq_gPlusA hpκ hε hφI
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong :
      (∫ φ in (phiAplus p)..(phiStar p.ε),
          (gPlusA p ∘ zPlusChart p) φ * (-Real.sin φ / (2 * p.κ ^ 2))) =
        ∫ φ in (phiAplus p)..(phiStar p.ε), Phi (zPlusChart p φ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (phiAplus p) (phiStar p.ε) = Ioc (phiAplus p) (phiStar p.ε) :=
      uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    have hμ : volume.restrict (Ioc (phiAplus p) (phiStar p.ε)) =
        volume.restrict (Ioo (phiAplus p) (phiStar p.ε)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact (Phi_eq_gPlusA hpκ hε hφI).symm
  have hzA := zPlusChart_phiAplus p hpκ hε
  have hzS := zPlusChart_phiStar p hε (eps_lt_one p)
  rw [← hcong, hsub, hzA, hzS]
  have hmul :
      (∫ z in ((3 : ℝ) / 4)..(0 : ℝ), gPlusA p z) =
        (-p.κ) * ∫ z in ((3 : ℝ) / 4)..(0 : ℝ),
          PhiA z / √(Pplus p.β₀ p.κ z) := by
    simpa [gPlusA] using
      intervalIntegral.integral_const_mul (-p.κ)
        (fun z => PhiA z / √(Pplus p.β₀ p.κ z))
  rw [hmul, intervalIntegral.integral_symm]
  ring

/-! ## Minus branch, zone A: `[φ_*, φ_A⁻]` -/

theorem intervalIntegrable_Phi_zMinus_A (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zMinusChart p φ))
      volume (phiStar p.ε) (phiAminus p) := by
  refine (intervalIntegrable_PhiA_zMinus p hpκ hε).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro φ hφI
  have hab : phiStar p.ε ≤ phiAminus p :=
    le_of_lt (phiStar_lt_phiAminus hpκ hε)
  have hI : φ ∈ Ioc (phiStar p.ε) (phiAminus p) := by
    rwa [uIoc_of_le hab] at hφI
  have hz := zMinusChart_mem_Icc_A hpκ hε ⟨le_of_lt hI.1, hI.2⟩
  simp [Phi, hz.2]

theorem integral_Phi_minusA (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    (∫ φ in (phiStar p.ε)..(phiAminus p), Phi (zMinusChart p φ)) =
      p.κ * ∫ z in (0 : ℝ)..((3 : ℝ) / 4),
        PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z) := by
  have hab : phiStar p.ε ≤ phiAminus p :=
    le_of_lt (phiStar_lt_phiAminus hpκ hε)
  have hf : ContinuousOn (zMinusChart p) (uIcc (phiStar p.ε) (phiAminus p)) :=
    (continuous_zMinusChart p).continuousOn
  have hff' : ∀ φ ∈ Ioo (min (phiStar p.ε) (phiAminus p))
      (max (phiStar p.ε) (phiAminus p)),
      HasDerivWithinAt (zMinusChart p) (Real.sin φ / (2 * p.κ ^ 2))
        (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_zMinusChart p hpκ φ
  have hg_cont : ContinuousOn (gMinusA p)
      (zMinusChart p '' Ioo (min (phiStar p.ε) (phiAminus p))
        (max (phiStar p.ε) (phiAminus p))) := by
    rw [min_eq_left hab, max_eq_right hab]
    have h : ContinuousOn (gMinusA p) (Ioo (0 : ℝ) ((3 : ℝ) / 4)) := by
      simpa [gMinusA] using
        (ContinuousOn.mul
          (continuousOn_const : ContinuousOn (fun _ : ℝ => p.κ) _)
          (continuousOn_PhiA_overMinus_Ioo p))
    refine h.mono ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zMinusChart_mem_Ioo_A hpκ hε hφ
  have hg1 : IntegrableOn (gMinusA p)
      (zMinusChart p '' uIcc (phiStar p.ε) (phiAminus p)) := by
    rw [uIcc_of_le hab]
    have hI : IntegrableOn (gMinusA p) (Icc (0 : ℝ) (3 / 4)) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le
        (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      simpa [gMinusA] using
        (intervalIntegrable_PhiA_overMinus p).const_mul p.κ
    refine hI.mono_set ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zMinusChart_mem_Icc_A hpκ hε hφ
  have hg2 : IntegrableOn
      (fun φ => (gMinusA p ∘ zMinusChart p) φ * (Real.sin φ / (2 * p.κ ^ 2)))
      (uIcc (phiStar p.ε) (phiAminus p)) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (intervalIntegrable_Phi_zMinus_A p hpκ hε).congr ?_
    have hIeq : Ι (phiStar p.ε) (phiAminus p) = Ioc (phiStar p.ε) (phiAminus p) :=
      uIoc_of_le hab
    rw [hIeq]
    have hμ : volume.restrict (Ioc (phiStar p.ε) (phiAminus p)) =
        volume.restrict (Ioo (phiStar p.ε) (phiAminus p)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact Phi_eq_gMinusA hpκ hε hφI
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong :
      (∫ φ in (phiStar p.ε)..(phiAminus p),
          (gMinusA p ∘ zMinusChart p) φ * (Real.sin φ / (2 * p.κ ^ 2))) =
        ∫ φ in (phiStar p.ε)..(phiAminus p), Phi (zMinusChart p φ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (phiStar p.ε) (phiAminus p) = Ioc (phiStar p.ε) (phiAminus p) :=
      uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    have hμ : volume.restrict (Ioc (phiStar p.ε) (phiAminus p)) =
        volume.restrict (Ioo (phiStar p.ε) (phiAminus p)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact (Phi_eq_gMinusA hpκ hε hφI).symm
  have hzS := zMinusChart_phiStar p hε (eps_lt_one p)
  have hzA := zMinusChart_phiAminus p hpκ hε
  rw [← hcong, hsub, hzS, hzA]
  have hmul :
      (∫ z in (0 : ℝ)..((3 : ℝ) / 4), gMinusA p z) =
        p.κ * ∫ z in (0 : ℝ)..((3 : ℝ) / 4),
          PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z) := by
    simpa [gMinusA] using
      intervalIntegral.integral_const_mul p.κ
        (fun z => PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z))
  rw [hmul]

/-! ## Minus branch, zone B: `[φ_A⁻, π]` -/

theorem continuousOn_PhiB_zMinus_B (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    ContinuousOn (fun φ => PhiB (zMinusChart p φ))
      (Icc (phiAminus p) Real.pi) :=
  (continuousOn_PhiB_Icc (by norm_num : (0 : ℝ) < 3 / 4)
      (le_of_lt p.zMinus_gt_three_quarters)).comp
    (continuous_zMinusChart p).continuousOn
    fun φ hφ => zMinusChart_mem_Icc_B hpκ hε hφ

theorem intervalIntegrable_PhiB_zMinus_B (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => PhiB (zMinusChart p φ))
      volume (phiAminus p) Real.pi := by
  have hab : phiAminus p ≤ Real.pi := le_of_lt (phiAminus_mem hε).2
  have h := continuousOn_PhiB_zMinus_B p hpκ hε
  rw [← uIcc_of_le hab] at h
  exact h.intervalIntegrable

theorem intervalIntegrable_Phi_zMinus_B (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zMinusChart p φ))
      volume (phiAminus p) Real.pi := by
  have hab : phiAminus p ≤ Real.pi := le_of_lt (phiAminus_mem hε).2
  refine (intervalIntegrable_PhiB_zMinus_B p hpκ hε).congr ?_
  have hIeq : Ι (phiAminus p) Real.pi = Ioc (phiAminus p) Real.pi := uIoc_of_le hab
  rw [hIeq]
  have hμ : volume.restrict (Ioc (phiAminus p) Real.pi) =
      volume.restrict (Ioo (phiAminus p) Real.pi) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [hμ]
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro φ hφ
  have hz := zMinusChart_mem_Ioo_B hpκ hε hφ
  simp [Phi, not_le.mpr hz.1]

theorem integral_Phi_minusB (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    (∫ φ in (phiAminus p)..Real.pi, Phi (zMinusChart p φ)) =
      p.κ * IBminus p := by
  have hab : phiAminus p ≤ Real.pi := le_of_lt (phiAminus_mem hε).2
  have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
  have hf : ContinuousOn (zMinusChart p) (uIcc (phiAminus p) Real.pi) :=
    (continuous_zMinusChart p).continuousOn
  have hff' : ∀ φ ∈ Ioo (min (phiAminus p) Real.pi) (max (phiAminus p) Real.pi),
      HasDerivWithinAt (zMinusChart p) (Real.sin φ / (2 * p.κ ^ 2))
        (Ioi φ) φ := fun φ _ =>
    hasDerivWithinAt_zMinusChart p hpκ φ
  have hg_cont : ContinuousOn (gMinusB p)
      (zMinusChart p '' Ioo (min (phiAminus p) Real.pi)
        (max (phiAminus p) Real.pi)) := by
    rw [min_eq_left hab, max_eq_right hab]
    have h : ContinuousOn (gMinusB p) (Ioo ((3 : ℝ) / 4) p.zMinus) := by
      simpa [gMinusB] using
        (ContinuousOn.mul
          (continuousOn_const : ContinuousOn (fun _ : ℝ => p.κ) _)
          (continuousOn_PhiB_overMinus_Ioo p))
    refine h.mono ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zMinusChart_mem_Ioo_B hpκ hε hφ
  have hg1 : IntegrableOn (gMinusB p)
      (zMinusChart p '' uIcc (phiAminus p) Real.pi) := by
    rw [uIcc_of_le hab]
    have hI : IntegrableOn (gMinusB p) (Icc ((3 : ℝ) / 4) p.zMinus) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hle]
      simpa [gMinusB] using
        (intervalIntegrable_PhiB_overMinus p).const_mul p.κ
    refine hI.mono_set ?_
    intro z hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact zMinusChart_mem_Icc_B hpκ hε hφ
  have hg2 : IntegrableOn
      (fun φ => (gMinusB p ∘ zMinusChart p) φ * (Real.sin φ / (2 * p.κ ^ 2)))
      (uIcc (phiAminus p) Real.pi) := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine (intervalIntegrable_Phi_zMinus_B p hpκ hε).congr ?_
    have hIeq : Ι (phiAminus p) Real.pi = Ioc (phiAminus p) Real.pi :=
      uIoc_of_le hab
    rw [hIeq]
    have hμ : volume.restrict (Ioc (phiAminus p) Real.pi) =
        volume.restrict (Ioo (phiAminus p) Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact Phi_eq_gMinusB hpκ hε hφI
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
  have hcong :
      (∫ φ in (phiAminus p)..Real.pi,
          (gMinusB p ∘ zMinusChart p) φ * (Real.sin φ / (2 * p.κ ^ 2))) =
        ∫ φ in (phiAminus p)..Real.pi, Phi (zMinusChart p φ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIeq : Ι (phiAminus p) Real.pi = Ioc (phiAminus p) Real.pi :=
      uIoc_of_le hab
    rw [hIeq, ← ae_restrict_iff' measurableSet_Ioc]
    have hμ : volume.restrict (Ioc (phiAminus p) Real.pi) =
        volume.restrict (Ioo (phiAminus p) Real.pi) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hμ]
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro φ hφI
    exact (Phi_eq_gMinusB hpκ hε hφI).symm
  have hzA := zMinusChart_phiAminus p hpκ hε
  have hzπ := zMinusChart_pi p hpκ
  have hIB := IBminus_eq_over p
  rw [← hcong, hsub, hzA, hzπ]
  have hmul :
      (∫ z in ((3 : ℝ) / 4)..p.zMinus, gMinusB p z) =
        p.κ * ∫ z in ((3 : ℝ) / 4)..p.zMinus,
          PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z) := by
    simpa [gMinusB] using
      intervalIntegral.integral_const_mul p.κ
        (fun z => PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z))
  rw [hmul, hIB]

/-! ## Assembly `∫₀^{2π} Φ(z(φ)) dφ = 2 κ Iover` -/

theorem intervalIntegrable_Phi_zPlus_zero_phiStar (p : RealNorm)
    (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zPlusChart p φ))
      volume 0 (phiStar p.ε) :=
  (intervalIntegrable_Phi_zPlus_B p hpκ hε).trans
    (intervalIntegrable_Phi_zPlus_A p hpκ hε)

theorem intervalIntegrable_Phi_zMinus_phiStar_pi (p : RealNorm)
    (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zMinusChart p φ))
      volume (phiStar p.ε) Real.pi :=
  (intervalIntegrable_Phi_zMinus_A p hpκ hε).trans
    (intervalIntegrable_Phi_zMinus_B p hpκ hε)

theorem integral_Phi_plus_zero_phiStar (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    (∫ φ in (0 : ℝ)..(phiStar p.ε), Phi (zPlusChart p φ)) =
      p.κ * (IBplus p hε +
        ∫ z in (0 : ℝ)..((3 : ℝ) / 4), PhiA z / √(Pplus p.β₀ p.κ z)) := by
  have h0 := intervalIntegrable_Phi_zPlus_B p hpκ hε
  have h1 := intervalIntegrable_Phi_zPlus_A p hpκ hε
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals h0 h1).symm
  rw [hsplit, integral_Phi_plusB p hpκ hε, integral_Phi_plusA p hpκ hε]
  ring

theorem integral_Phi_minus_phiStar_pi (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    (∫ φ in (phiStar p.ε)..Real.pi, Phi (zMinusChart p φ)) =
      p.κ * (IBminus p +
        ∫ z in (0 : ℝ)..((3 : ℝ) / 4),
          PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z)) := by
  have h0 := intervalIntegrable_Phi_zMinus_A p hpκ hε
  have h1 := intervalIntegrable_Phi_zMinus_B p hpκ hε
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals h0 h1).symm
  rw [hsplit, integral_Phi_minusA p hpκ hε, integral_Phi_minusB p hpκ hε]
  ring

theorem intervalIntegrable_Phi_zChart_zero_pi (p : RealNorm)
    (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zChart p φ)) volume 0 Real.pi := by
  have hε1 := eps_lt_one p
  have hφ := phiStar_mem hε hε1
  have h0 : IntervalIntegrable (fun φ => Phi (zChart p φ))
      volume 0 (phiStar p.ε) := by
    refine (intervalIntegrable_Phi_zPlus_zero_phiStar p hpκ hε).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ hφI
    have hab : (0 : ℝ) ≤ phiStar p.ε := le_of_lt hφ.1
    have hI : φ ∈ Ioc (0 : ℝ) (phiStar p.ε) := by
      rwa [uIoc_of_le hab] at hφI
    exact congrArg Phi (zChart_eq_zPlus hpκ (le_of_lt hI.1) hI.2).symm
  have h1 : IntervalIntegrable (fun φ => Phi (zChart p φ))
      volume (phiStar p.ε) Real.pi := by
    refine (intervalIntegrable_Phi_zMinus_phiStar_pi p hpκ hε).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ hφI
    have hab : phiStar p.ε ≤ Real.pi := le_of_lt hφ.2
    have hI : φ ∈ Ioc (phiStar p.ε) Real.pi := by
      rwa [uIoc_of_le hab] at hφI
    exact congrArg Phi (zChart_eq_zMinus hpκ (le_of_lt hI.1) hI.2).symm
  exact h0.trans h1

theorem integral_Phi_zChart_zero_pi (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    (∫ φ in (0 : ℝ)..Real.pi, Phi (zChart p φ)) =
      p.κ * Iover p hε := by
  have hε1 := eps_lt_one p
  have hφ := phiStar_mem hε hε1
  have hab0 : (0 : ℝ) ≤ phiStar p.ε := le_of_lt hφ.1
  have hab1 : phiStar p.ε ≤ Real.pi := le_of_lt hφ.2
  have hL : IntervalIntegrable (fun φ => Phi (zChart p φ))
      volume 0 (phiStar p.ε) := by
    refine (intervalIntegrable_Phi_zPlus_zero_phiStar p hpκ hε).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ hφI
    have hI : φ ∈ Ioc (0 : ℝ) (phiStar p.ε) := by
      rwa [uIoc_of_le hab0] at hφI
    exact congrArg Phi (zChart_eq_zPlus hpκ (le_of_lt hI.1) hI.2).symm
  have hR : IntervalIntegrable (fun φ => Phi (zChart p φ))
      volume (phiStar p.ε) Real.pi := by
    refine (intervalIntegrable_Phi_zMinus_phiStar_pi p hpκ hε).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ hφI
    have hI : φ ∈ Ioc (phiStar p.ε) Real.pi := by
      rwa [uIoc_of_le hab1] at hφI
    exact congrArg Phi (zChart_eq_zMinus hpκ (le_of_lt hI.1) hI.2).symm
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals hL hR).symm
  have hplus :
      (∫ φ in (0 : ℝ)..(phiStar p.ε), Phi (zChart p φ)) =
        ∫ φ in (0 : ℝ)..(phiStar p.ε), Phi (zPlusChart p φ) := by
    refine intervalIntegral.integral_congr ?_
    intro φ hφI
    have hI : φ ∈ Icc (0 : ℝ) (phiStar p.ε) := by
      rwa [uIcc_of_le hab0] at hφI
    exact congrArg Phi (zChart_eq_zPlus hpκ hI.1 hI.2)
  have hminus :
      (∫ φ in (phiStar p.ε)..Real.pi, Phi (zChart p φ)) =
        ∫ φ in (phiStar p.ε)..Real.pi, Phi (zMinusChart p φ) := by
    refine intervalIntegral.integral_congr ?_
    intro φ hφI
    have hI : φ ∈ Icc (phiStar p.ε) Real.pi := by
      rwa [uIcc_of_le hab1] at hφI
    exact congrArg Phi (zChart_eq_zMinus hpκ hI.1 hI.2)
  rw [hsplit, hplus, hminus, integral_Phi_plus_zero_phiStar p hpκ hε,
    integral_Phi_minus_phiStar_pi p hpκ hε]
  have hIA := IA_eq_over_sum p hε
  simp only [Iover, hIA]
  ring

theorem Phi_zChart_reflect (p : RealNorm) (φ : ℝ) :
    Phi (zChart p (2 * Real.pi - φ)) = Phi (zChart p φ) := by
  rw [zChart_reflect]

theorem intervalIntegrable_Phi_zChart_pi_two_pi (p : RealNorm)
    (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zChart p φ))
      volume Real.pi (2 * Real.pi) := by
  have h0 := intervalIntegrable_Phi_zChart_zero_pi p hpκ hε
  have hcomp := h0.comp_sub_left (2 * Real.pi)
  have e0 : 2 * Real.pi - Real.pi = Real.pi := by ring
  have e1 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
  rw [e0, e1] at hcomp
  refine hcomp.symm.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro φ _; exact Phi_zChart_reflect p φ

theorem integral_Phi_zChart_pi_two_pi (p : RealNorm) (_hpκ : 0 < p.κ)
    (_hε : 0 < p.ε) :
    (∫ φ in Real.pi..(2 * Real.pi), Phi (zChart p φ)) =
      ∫ φ in (0 : ℝ)..Real.pi, Phi (zChart p φ) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun φ => Phi (zChart p φ)) (2 * Real.pi)
    (a := Real.pi) (b := 2 * Real.pi)
  have h0 : 2 * Real.pi - 2 * Real.pi = 0 := by ring
  have h1 : 2 * Real.pi - Real.pi = Real.pi := by ring
  rw [h0, h1] at h
  have hcong :
      (∫ φ in Real.pi..(2 * Real.pi), Phi (zChart p (2 * Real.pi - φ))) =
        ∫ φ in Real.pi..(2 * Real.pi), Phi (zChart p φ) :=
    intervalIntegral.integral_congr fun φ _ => Phi_zChart_reflect p φ
  rw [← hcong, h]

theorem intervalIntegrable_Phi_zChart (p : RealNorm) (hpκ : 0 < p.κ)
    (hε : 0 < p.ε) :
    IntervalIntegrable (fun φ => Phi (zChart p φ))
      volume 0 (2 * Real.pi) :=
  (intervalIntegrable_Phi_zChart_zero_pi p hpκ hε).trans
    (intervalIntegrable_Phi_zChart_pi_two_pi p hpκ hε)

theorem integral_Phi_dphi_eq_2kappa_Iover {p : RealNorm} (hpκ : 0 < p.κ)
    (_hεw : p.ε ≤ 1 / 5) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Phi (zChart p φ)) =
      2 * p.κ * Iover p (p.eps_pos_of_kappa_pos hpκ) := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have h0 := intervalIntegrable_Phi_zChart_zero_pi p hpκ hε
  have h1 := intervalIntegrable_Phi_zChart_pi_two_pi p hpκ hε
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals h0 h1).symm
  rw [hsplit, integral_Phi_zChart_pi_two_pi p hpκ hε,
    integral_Phi_zChart_zero_pi p hpκ hε]
  ring

end LeanEhpD3.CoareaJacSub
