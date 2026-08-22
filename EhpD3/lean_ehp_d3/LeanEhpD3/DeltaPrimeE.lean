import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.GammaBeta
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaPrimeClose

/-!
# `m₀ = ½ B(½,⅙) = 3π / B(½,⅔)`
-/

namespace LeanEhpD3.DeltaPrimeE

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.GammaBeta LeanEhpD3.BetaBound
open LeanEhpD3.DeltaPrimeClose

theorem neg_five_sixths_eq : -(5 : ℝ) / 6 = -((5 : ℝ) / 6) := by ring
theorem neg_one_half_eq : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring

noncomputable def m0Fun (s : ℝ) : ℝ := (1 - s ^ 2) ^ (-((5 : ℝ) / 6))

noncomputable def m0 : ℝ := ∫ s in (0 : ℝ)..1, m0Fun s

theorem cont_m0Fun_left : ContinuousOn m0Fun (Icc (0 : ℝ) (1 / 2)) := by
  unfold m0Fun
  apply ContinuousOn.rpow_const (by fun_prop)
  intro s hs
  have hs2 : s ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith [hs.1, hs.2]
  exact Or.inl (by linarith)

theorem intervalIntegrable_m0_left : IntervalIntegrable m0Fun volume 0 (1 / 2) := by
  have hc : ContinuousOn m0Fun (uIcc (0 : ℝ) (1 / 2)) := by
    rw [uIcc_of_le (by norm_num)]
    exact cont_m0Fun_left
  exact hc.intervalIntegrable

theorem intervalIntegrable_one_sub_neg_five_sixths :
    IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-((5 : ℝ) / 6))) volume (1 / 2) 1 := by
  have h : IntervalIntegrable (fun u : ℝ => u ^ (-((5 : ℝ) / 6))) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := h.comp_sub_left (1 : ℝ)
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2] at h'
  exact h'.symm

theorem m0Fun_le_one_sub {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    m0Fun s ≤ (1 - s) ^ (-((5 : ℝ) / 6)) := by
  have h1s : 0 < 1 - s := by linarith
  have hle : 1 - s ≤ 1 - s ^ 2 := by nlinarith [sq_nonneg s, hs0]
  exact Real.rpow_le_rpow_of_exponent_nonpos h1s hle (by norm_num)

theorem cont_m0Fun_oo : ContinuousOn m0Fun (Ioo (0 : ℝ) 1) := by
  unfold m0Fun
  apply ContinuousOn.rpow_const (by fun_prop)
  intro s hs
  have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2, sq_nonneg s]
  exact Or.inl (ne_of_gt this)

theorem cont_m0Fun_right_oo : ContinuousOn m0Fun (Ioo (1 / 2 : ℝ) 1) :=
  cont_m0Fun_oo.mono fun s hs => ⟨lt_trans (by norm_num) hs.1, hs.2⟩

theorem intervalIntegrable_m0_right : IntervalIntegrable m0Fun volume (1 / 2) 1 := by
  have hab : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hbound := intervalIntegrable_one_sub_neg_five_sixths
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun s : ℝ => (1 - s) ^ (-((5 : ℝ) / 6)))
      (Ioc (1 / 2) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable m0Fun (volume.restrict (Ioc (1 / 2) 1)) := by
    have hc := cont_m0Fun_right_oo.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hμ : volume.restrict (Ioc (1 / 2 : ℝ) 1) =
        volume.restrict (Ioo (1 / 2 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hμ]
  have hnorm : ∀ᵐ s ∂volume.restrict (Ioc (1 / 2) 1),
      ‖m0Fun s‖ ≤ (1 - s) ^ (-((5 : ℝ) / 6)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
    have : |m0Fun s| ≤ (1 - s) ^ (-((5 : ℝ) / 6)) := by
      rcases eq_or_lt_of_le hs.2 with h1 | h1
      · subst h1
        simp only [m0Fun, one_pow, sub_self,
          Real.zero_rpow (by norm_num : (-((5 : ℝ) / 6)) ≠ 0), abs_zero]
        exact le_rfl
      · have hs0 : 0 ≤ s := le_trans (by norm_num) (le_of_lt hs.1)
        have hle := m0Fun_le_one_sub hs0 h1
        have hnn : 0 ≤ m0Fun s := Real.rpow_nonneg (by nlinarith [hs0, h1]) _
        rwa [abs_of_nonneg hnn]
    simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem intervalIntegrable_m0 : IntervalIntegrable m0Fun volume 0 1 :=
  intervalIntegrable_m0_left.trans intervalIntegrable_m0_right

theorem intervalIntegrable_m0_subset {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable m0Fun volume a b :=
  intervalIntegrable_m0.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb) le_rfl

theorem intervalIntegrable_betaFun16_subset {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable betaFun16 volume a b :=
  intble16.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb) le_rfl

theorem cont_m0Fun_sqrt_window {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    ContinuousOn m0Fun (uIcc (√δ) (√(1 - η))) := by
  have hδη : δ ≤ 1 - η := by linarith
  have hle : √δ ≤ √(1 - η) := Real.sqrt_le_sqrt hδη
  rw [uIcc_of_le hle]
  unfold m0Fun
  apply ContinuousOn.rpow_const (by fun_prop)
  intro s hs
  have hs0 : 0 ≤ s := le_trans (sqrt_nonneg _) hs.1
  have hsq : s ^ 2 ≤ 1 - η := by
    have : s ≤ √(1 - η) := hs.2
    have hη0 : 0 ≤ 1 - η := by linarith
    have := (sq_le_sq₀ hs0 (sqrt_nonneg _)).mpr this
    rwa [sq_sqrt hη0] at this
  exact Or.inl (by linarith)

theorem sqrt_image_window {δ η : ℝ} (_hδ : 0 < δ) (_hη : 0 < η) (h : δ + η < 1) :
    (fun t : ℝ => √t) '' uIcc δ (1 - η) ⊆ uIcc (√δ) (√(1 - η)) := by
  have hδη : δ ≤ 1 - η := by linarith
  have hle : √δ ≤ √(1 - η) := Real.sqrt_le_sqrt hδη
  rw [uIcc_of_le hδη, uIcc_of_le hle]
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨Real.sqrt_le_sqrt hx.1, Real.sqrt_le_sqrt hx.2⟩

theorem m0Fun_sqrt_mul {u : ℝ} (hu0 : 0 < u) :
    m0Fun (√u) * (1 / (2 * √u)) = ((1 : ℝ) / 2) * betaFun16 u := by
  have hinv : (√u)⁻¹ = u ^ (-((1 : ℝ) / 2)) := by
    rw [sqrt_eq_rpow, Real.rpow_neg hu0.le]
  simp only [m0Fun, betaFun16]
  rw [sq_sqrt (le_of_lt hu0)]
  have : 1 / (2 * √u) = ((1 : ℝ) / 2) * (√u)⁻¹ := by
    field_simp [mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (sqrt_ne_zero'.mpr hu0)]
  rw [this, hinv]
  ring

theorem m0_window_eq {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    (∫ s in √δ..√(1 - η), m0Fun s) =
      ((1 : ℝ) / 2) * ∫ u in δ..(1 - η), betaFun16 u := by
  have hδη : δ ≤ 1 - η := by linarith
  have hf : ∀ x ∈ uIcc δ (1 - η),
      HasDerivAt (fun t : ℝ => √t) (1 / (2 * √x)) x := by
    intro x hx
    rw [uIcc_of_le hδη] at hx
    exact hasDerivAt_sqrt (ne_of_gt (lt_of_lt_of_le hδ hx.1))
  have hf' : ContinuousOn (fun x : ℝ => 1 / (2 * √x)) (uIcc δ (1 - η)) := by
    rw [uIcc_of_le hδη]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuous_const.mul continuous_sqrt).continuousOn
    · intro x hx
      exact mul_ne_zero (by norm_num) (sqrt_ne_zero'.mpr (lt_of_lt_of_le hδ hx.1))
  have hg : ContinuousOn m0Fun ((fun t : ℝ => √t) '' uIcc δ (1 - η)) :=
    (cont_m0Fun_sqrt_window hδ hη h).mono (sqrt_image_window hδ hη h)
  have hcomp :=
    intervalIntegral.integral_comp_mul_deriv' (f := fun t : ℝ => √t)
      (f' := fun x : ℝ => 1 / (2 * √x)) (g := m0Fun) hf hf' hg
  have hcongr : ∀ u ∈ uIcc δ (1 - η),
      m0Fun (√u) * (1 / (2 * √u)) = ((1 : ℝ) / 2) * betaFun16 u := by
    intro u hu
    rw [uIcc_of_le hδη] at hu
    exact m0Fun_sqrt_mul (lt_of_lt_of_le hδ hu.1)
  have hrew :
      (∫ u in δ..(1 - η), m0Fun (√u) * (1 / (2 * √u))) =
        ((1 : ℝ) / 2) * ∫ u in δ..(1 - η), betaFun16 u := by
    have hmul :
        (∫ u in δ..(1 - η), ((1 : ℝ) / 2) * betaFun16 u) =
          ((1 : ℝ) / 2) * ∫ u in δ..(1 - η), betaFun16 u :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul]
    exact intervalIntegral.integral_congr hcongr
  have hcomp' :
      (∫ u in δ..(1 - η), m0Fun (√u) * (1 / (2 * √u))) =
        ∫ s in √δ..√(1 - η), m0Fun s := by
    simpa [Function.comp] using hcomp
  exact hcomp'.symm.trans hrew

theorem two_rpow_five_sixths_le_two : (2 : ℝ) ^ ((5 : ℝ) / 6) ≤ 2 := by
  have h : (2 : ℝ) ^ ((5 : ℝ) / 6) ≤ (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at h

theorem half_neg_five_sixths :
    ((1 : ℝ) / 2) ^ (-((5 : ℝ) / 6)) = (2 : ℝ) ^ ((5 : ℝ) / 6) := by
  rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ from one_div _,
    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num),
    inv_inv]

theorem m0Fun_le_two {s δ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ √δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |m0Fun s| ≤ 2 := by
  have hδs : 0 ≤ √δ := sqrt_nonneg _
  have hs2 : s ^ 2 ≤ δ := by
    have := (sq_le_sq₀ hs0 hδs).mpr hs
    rwa [sq_sqrt (le_of_lt hδ)] at this
  have hpos : (1 : ℝ) / 2 ≤ 1 - s ^ 2 := by nlinarith [hδ1, hs2]
  have hnn : 0 ≤ m0Fun s :=
    Real.rpow_nonneg (by nlinarith [hs2, hδ.le] : (0 : ℝ) ≤ 1 - s ^ 2) _
  have hpow : m0Fun s ≤ ((1 : ℝ) / 2) ^ (-((5 : ℝ) / 6)) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hpos (by norm_num)
  rw [abs_of_nonneg hnn]
  rw [half_neg_five_sixths] at hpow
  exact hpow.trans two_rpow_five_sixths_le_two

theorem m0_left_remainder {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |∫ s in (0 : ℝ)..√δ, m0Fun s| ≤ 2 * √δ := by
  have hδs : 0 ≤ √δ := sqrt_nonneg _
  have hsqrt_le : √δ ≤ 1 := (sqrt_le_iff.mpr ⟨by linarith, by nlinarith [hδ1]⟩)
  have hf := intervalIntegrable_m0_subset (by linarith) hsqrt_le hδs
  have hb : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 (√δ) :=
    intervalIntegrable_const
  have hmono :
      (∫ s in (0 : ℝ)..√δ, |m0Fun s|) ≤ ∫ _s in (0 : ℝ)..√δ, (2 : ℝ) :=
    intervalIntegral.integral_mono_on hδs hf.abs hb fun s hs =>
      m0Fun_le_two hs.1 hs.2 hδ hδ1
  have habs :
      |∫ s in (0 : ℝ)..√δ, m0Fun s| ≤ ∫ s in (0 : ℝ)..√δ, |m0Fun s| :=
    abs_integral_le_integral_abs hδs
  have hconst : (∫ _s in (0 : ℝ)..√δ, (2 : ℝ)) = 2 * √δ := by
    simp [mul_comm]
  linarith

theorem integral_one_sub_neg_five_sixths {a : ℝ} (_ha : a ≤ 1) :
    (∫ s in a..1, (1 - s) ^ (-((5 : ℝ) / 6))) =
      6 * (1 - a) ^ ((1 : ℝ) / 6) := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => u ^ (-((5 : ℝ) / 6))) (d := (1 : ℝ)) (a := a) (b := 1)
  have h1 : (1 : ℝ) - 1 = 0 := by ring
  have h2 : (1 : ℝ) - a = 1 - a := rfl
  rw [h1] at h
  have hr := integral_rpow (r := -((5 : ℝ) / 6)) (a := (0 : ℝ)) (b := 1 - a)
    (Or.inl (by norm_num : (-1 : ℝ) < -((5 : ℝ) / 6)))
  have h0 : (0 : ℝ) ^ (-((5 : ℝ) / 6) + 1) = 0 := by
    have : -((5 : ℝ) / 6) + 1 = (1 : ℝ) / 6 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -((5 : ℝ) / 6) + 1 = (1 : ℝ) / 6 := by ring
  rw [h, hr, h0, hden]
  have hne : (1 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

theorem m0_right_remainder {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |∫ s in √(1 - η)..1, m0Fun s| ≤ 6 * η ^ ((1 : ℝ) / 6) := by
  have ha : √(1 - η) ≤ 1 := (sqrt_le_iff.mpr ⟨by linarith, by linarith⟩)
  have hf := intervalIntegrable_m0_subset (sqrt_nonneg _) le_rfl ha
  have hb := intervalIntegrable_one_sub_neg_five_sixths.mono (by
    rw [uIcc_of_le ha, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    refine Icc_subset_Icc ?_ le_rfl
    have : (1 : ℝ) / 2 ≤ √(1 - η) := by
      have hη0 : 0 ≤ 1 - η := by linarith
      exact (Real.le_sqrt (by norm_num) hη0).mpr (by nlinarith [hη1])
    exact this) le_rfl
  have hmono :
      (∫ s in √(1 - η)..1, |m0Fun s|) ≤
        ∫ s in √(1 - η)..1, (1 - s) ^ (-((5 : ℝ) / 6)) := by
    refine intervalIntegral.integral_mono_on ha hf.abs hb fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · simp only [m0Fun, h1, one_pow, sub_self,
        Real.zero_rpow (by norm_num : (-((5 : ℝ) / 6)) ≠ 0), abs_zero]
      simp [h1, Real.zero_rpow (by norm_num : (-((5 : ℝ) / 6)) ≠ 0)]
    · have hs0 : 0 ≤ s := le_trans (sqrt_nonneg _) hs.1
      have hnn : 0 ≤ m0Fun s :=
        Real.rpow_nonneg (by nlinarith [hs0, h1]) _
      rw [abs_of_nonneg hnn]
      exact m0Fun_le_one_sub hs0 h1
  have habs :
      |∫ s in √(1 - η)..1, m0Fun s| ≤ ∫ s in √(1 - η)..1, |m0Fun s| :=
    abs_integral_le_integral_abs ha
  have hinter := integral_one_sub_neg_five_sixths ha
  have hbound : 6 * ((1 - √(1 - η)) ^ ((1 : ℝ) / 6)) ≤ 6 * η ^ ((1 : ℝ) / 6) := by
    have hle : 1 - √(1 - η) ≤ η := by
      have hη0 : 0 ≤ 1 - η := by linarith
      have : (1 - η) ^ 2 ≤ 1 - η := by nlinarith [hη1, hη.le]
      have : 1 - η ≤ √(1 - η) := le_sqrt_of_sq_le this
      linarith
    have hnn : 0 ≤ 1 - √(1 - η) := sub_nonneg.mpr (sqrt_le_one.mpr (by linarith))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnn hle (by norm_num)) (by norm_num)
  linarith [habs, hmono, hinter, hbound]

theorem m0_split {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    m0 = (∫ s in (0 : ℝ)..√δ, m0Fun s) + (∫ s in √δ..√(1 - η), m0Fun s) +
      ∫ s in √(1 - η)..1, m0Fun s := by
  have hδη : δ ≤ 1 - η := by linarith
  have hle : √δ ≤ √(1 - η) := Real.sqrt_le_sqrt hδη
  have h0s : (0 : ℝ) ≤ √δ := sqrt_nonneg _
  have h1s : √(1 - η) ≤ 1 := (sqrt_le_iff.mpr ⟨by linarith, by linarith⟩)
  have h0 : IntervalIntegrable m0Fun volume 0 (√δ) :=
    intervalIntegrable_m0_subset (by linarith) (le_trans hle h1s) h0s
  have h1 : IntervalIntegrable m0Fun volume (√δ) (√(1 - η)) :=
    intervalIntegrable_m0_subset h0s h1s hle
  have h2 : IntervalIntegrable m0Fun volume (√(1 - η)) 1 :=
    intervalIntegrable_m0_subset (sqrt_nonneg _) le_rfl h1s
  have hadd := integral_add_adjacent_intervals h0 h1
  have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
  simp only [m0]
  linarith

theorem B16_split {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    B16 = (∫ u in (0 : ℝ)..δ, betaFun16 u) + (∫ u in δ..(1 - η), betaFun16 u) +
      ∫ u in (1 - η)..1, betaFun16 u := by
  have hδη : δ ≤ 1 - η := by linarith
  have h0 : IntervalIntegrable betaFun16 volume 0 δ :=
    intervalIntegrable_betaFun16_subset (by linarith) (by linarith) hδ.le
  have h1 : IntervalIntegrable betaFun16 volume δ (1 - η) :=
    intervalIntegrable_betaFun16_subset hδ.le (by linarith) hδη
  have h2 : IntervalIntegrable betaFun16 volume (1 - η) 1 :=
    intervalIntegrable_betaFun16_subset (by linarith) le_rfl (by linarith)
  have hadd := integral_add_adjacent_intervals h0 h1
  have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
  simp only [B16]
  linarith

theorem abs_betaFun16_left {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    |betaFun16 u| ≤ 2 * u ^ (-(1 : ℝ) / 2) := by
  have h1u : (1 : ℝ) / 2 ≤ 1 - u := by linarith
  have hpow : 0 ≤ u ^ (-(1 : ℝ) / 2) := (Real.rpow_pos_of_pos hu0 _).le
  have hnn : 0 ≤ (1 - u) ^ (-(5 : ℝ) / 6) :=
    (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - u) _).le
  have hle : (1 - u) ^ (-(5 : ℝ) / 6) ≤ ((1 : ℝ) / 2) ^ (-(5 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) h1u (by norm_num)
  have h2 : ((1 : ℝ) / 2) ^ (-(5 : ℝ) / 6) ≤ 2 := by
    rw [neg_five_sixths_eq, half_neg_five_sixths]
    exact two_rpow_five_sixths_le_two
  simp only [betaFun16]
  rw [abs_mul, abs_of_nonneg hpow, abs_of_nonneg hnn]
  nlinarith [hle, h2]

theorem B16_left_remainder {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |∫ u in (0 : ℝ)..δ, betaFun16 u| ≤ 4 * √δ := by
  have hf := intervalIntegrable_betaFun16_subset (by linarith) (by linarith) hδ.le
  have hb : IntervalIntegrable (fun u : ℝ => (2 : ℝ) * u ^ (-(1 : ℝ) / 2))
      volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
  have hmono :
      (∫ u in (0 : ℝ)..δ, |betaFun16 u|) ≤
        ∫ u in (0 : ℝ)..δ, (2 : ℝ) * u ^ (-(1 : ℝ) / 2) :=
    intervalIntegral.integral_mono_on hδ.le hf.abs hb fun u hu => by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · subst h0
        simp only [betaFun16]
        have hz : (0 : ℝ) ^ (-(1 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
        rw [hz, zero_mul, abs_zero]
        simp
      · exact abs_betaFun16_left h0 (le_trans hu.2 hδ1)
  have habs :
      |∫ u in (0 : ℝ)..δ, betaFun16 u| ≤ ∫ u in (0 : ℝ)..δ, |betaFun16 u| :=
    abs_integral_le_integral_abs hδ.le
  have hmul :
      (∫ u in (0 : ℝ)..δ, (2 : ℝ) * u ^ (-(1 : ℝ) / 2)) =
        2 * ∫ u in (0 : ℝ)..δ, u ^ (-(1 : ℝ) / 2) :=
    intervalIntegral.integral_const_mul _ _
  have hr := integral_rpow (r := -(1 : ℝ) / 2) (a := (0 : ℝ)) (b := δ)
    (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))
  have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 2 + 1) = 0 := by
    have : -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 := by ring
  have hinter : (∫ u in (0 : ℝ)..δ, u ^ (-(1 : ℝ) / 2)) = 2 * √δ := by
    rw [hr, h0, hden, sqrt_eq_rpow]
    have hne : (1 : ℝ) ≠ 0 := by norm_num
    field_simp
    ring
  have : 2 * (2 * √δ) = 4 * √δ := by ring
  linarith [habs, hmono, hmul, hinter, this]

theorem abs_betaFun16_right {u : ℝ} (hu : (1 : ℝ) / 2 ≤ u) (hu1 : u < 1) :
    |betaFun16 u| ≤ 2 * (1 - u) ^ (-(5 : ℝ) / 6) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have h1u : 0 < 1 - u := by linarith
  have hpow : 0 ≤ u ^ (-(1 : ℝ) / 2) := (Real.rpow_pos_of_pos hu0 _).le
  have hnn : 0 ≤ (1 - u) ^ (-(5 : ℝ) / 6) := (Real.rpow_pos_of_pos h1u _).le
  have hle : u ^ (-(1 : ℝ) / 2) ≤ ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hu (by norm_num)
  have hhalf : ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 2) = √2 := by
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ from one_div _,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), neg_one_half_eq,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, sqrt_eq_rpow]
  have h2 : √2 ≤ 2 := by
    have : (2 : ℝ) ≤ 4 := by norm_num
    have := Real.sqrt_le_sqrt this
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at this
  simp only [betaFun16]
  rw [abs_mul, abs_of_nonneg hpow, abs_of_nonneg hnn]
  have : u ^ (-(1 : ℝ) / 2) ≤ 2 := le_trans (hle.trans_eq hhalf) h2
  nlinarith

theorem B16_right_remainder {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |∫ u in (1 - η)..1, betaFun16 u| ≤ 12 * η ^ ((1 : ℝ) / 6) := by
  have hab : 1 - η ≤ 1 := by linarith
  have hf := intervalIntegrable_betaFun16_subset (by linarith) le_rfl hab
  have hb : IntervalIntegrable
      (fun u : ℝ => (2 : ℝ) * (1 - u) ^ (-((5 : ℝ) / 6))) volume (1 - η) 1 :=
    (intervalIntegrable_one_sub_neg_five_sixths.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl).const_mul 2
  have hmono :
      (∫ u in (1 - η)..1, |betaFun16 u|) ≤
        ∫ u in (1 - η)..1, (2 : ℝ) * (1 - u) ^ (-((5 : ℝ) / 6)) := by
    refine intervalIntegral.integral_mono_on hab hf.abs hb fun u hu => ?_
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · subst h1
      simp only [betaFun16, one_pow, sub_self,
        Real.zero_rpow (by norm_num : (-(5 : ℝ) / 6) ≠ 0), mul_zero, abs_zero]
      simp [Real.zero_rpow (by norm_num : (-((5 : ℝ) / 6)) ≠ 0)]
    · have h :=
          abs_betaFun16_right (le_trans (by linarith : (1 : ℝ) / 2 ≤ 1 - η) hu.1) h1
      simpa [neg_five_sixths_eq] using h
  have habs :
      |∫ u in (1 - η)..1, betaFun16 u| ≤ ∫ u in (1 - η)..1, |betaFun16 u| :=
    abs_integral_le_integral_abs hab
  have hmul :
      (∫ u in (1 - η)..1, (2 : ℝ) * (1 - u) ^ (-((5 : ℝ) / 6))) =
        2 * ∫ u in (1 - η)..1, (1 - u) ^ (-((5 : ℝ) / 6)) :=
    intervalIntegral.integral_const_mul _ _
  have hinter := integral_one_sub_neg_five_sixths hab
  have hinter' : (∫ u in (1 - η)..1, (1 - u) ^ (-((5 : ℝ) / 6))) =
      6 * η ^ ((1 : ℝ) / 6) := by
    have : 1 - (1 - η) = η := by ring
    rwa [this] at hinter
  have h12 : 2 * (6 * η ^ ((1 : ℝ) / 6)) = 12 * η ^ ((1 : ℝ) / 6) := by ring
  linarith [habs, hmono, hmul, hinter', h12]

theorem m0_sub_half_B16_remainder {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1)
    (hδ1 : δ ≤ 1 / 2) (hη1 : η ≤ 1 / 2) :
    |m0 - ((1 : ℝ) / 2) * B16| ≤ 6 * √δ + 18 * η ^ ((1 : ℝ) / 6) := by
  have hm := m0_split hδ hη h
  have hB := B16_split hδ hη h
  have hw := m0_window_eq hδ hη h
  have hLm := m0_left_remainder hδ hδ1
  have hRm := m0_right_remainder hη hη1
  have hLB := B16_left_remainder hδ hδ1
  have hRB := B16_right_remainder hη hη1
  set Lm := ∫ s in (0 : ℝ)..√δ, m0Fun s
  set Rm := ∫ s in √(1 - η)..1, m0Fun s
  set LB := ∫ u in (0 : ℝ)..δ, betaFun16 u
  set RB := ∫ u in (1 - η)..1, betaFun16 u
  have hdecomp : m0 - ((1 : ℝ) / 2) * B16 =
      Lm + Rm - ((1 : ℝ) / 2) * LB - ((1 : ℝ) / 2) * RB := by
    linarith
  have habs :
      |m0 - ((1 : ℝ) / 2) * B16| ≤
        |Lm| + |Rm| + ((1 : ℝ) / 2) * |LB| + ((1 : ℝ) / 2) * |RB| := by
    rw [hdecomp]
    have h6 := abs_sum6 Lm Rm (-(((1 : ℝ) / 2) * LB)) (-(((1 : ℝ) / 2) * RB)) 0 0
    simp only [add_zero, abs_zero, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)] at h6
    convert h6 using 2
  have hLB' : ((1 : ℝ) / 2) * |LB| ≤ 2 * √δ := by nlinarith [hLB, sqrt_nonneg δ]
  have hRB' : ((1 : ℝ) / 2) * |RB| ≤ 6 * η ^ ((1 : ℝ) / 6) := by nlinarith [hRB]
  nlinarith [habs, hLm, hRm, hLB', hRB', sqrt_nonneg δ,
    Real.rpow_nonneg hη.le ((1 : ℝ) / 6)]

theorem m0_eq_half_B16 : m0 = ((1 : ℝ) / 2) * B16 := by
  have hzero : m0 - ((1 : ℝ) / 2) * B16 = 0 := by
    refine eq_zero_of_le_nat_sixth (C := (30 : ℝ)) (by norm_num) ?_
    intro n hn
    have hn0 : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4) hn)
    have hδ : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
    have hδ1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (2 : ℕ) ≤ 4) hn)
      have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      simpa using this
    have hsum : (n : ℝ)⁻¹ + (n : ℝ)⁻¹ < 1 := by
      have hn2 : (2 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (2 : ℕ) < 4) hn)
      have h2 : (n : ℝ)⁻¹ + (n : ℝ)⁻¹ = (2 : ℝ) / n := by field_simp; ring
      rw [h2]
      exact (div_lt_one hn0).mpr hn2
    have hrem := m0_sub_half_B16_remainder hδ hδ hsum hδ1 hδ1
    have hle : 6 * √((n : ℝ)⁻¹) + 18 * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) ≤
          30 * (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
      have hsqrt : √((n : ℝ)⁻¹) = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [sqrt_eq_rpow, Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have hinv6 : ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ (-((1 : ℝ) / 6)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have h12 : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (n : ℝ) ^ (-((1 : ℝ) / 6)) :=
        Real.rpow_le_rpow_of_exponent_le hn1
          (by norm_num : -((1 : ℝ) / 2) ≤ -((1 : ℝ) / 6))
      rw [hsqrt, hinv6]
      nlinarith [h12, Real.rpow_nonneg (Nat.cast_nonneg n) (-((1 : ℝ) / 6))]
    exact le_trans hrem hle
  linarith [hzero]

theorem m0_eq_three_pi_div_Beta : m0 = (3 : ℝ) * π / Beta := by
  rw [m0_eq_half_B16, half_B16_eq_three_pi_div_Beta]

/-- `m₀ ≤ 3.67`, from `π < 3.141593` and `B ≥ 2.57`. -/
theorem m0_le : m0 ≤ (367 : ℝ) / 100 := by
  have hπ : π < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    exact this
  have hB : (257 : ℝ) / 100 ≤ Beta := Beta_ge
  have hBpos : (0 : ℝ) < Beta := lt_of_lt_of_le (by norm_num) hB
  have hnum : (3 : ℝ) * π < (3 : ℝ) * ((3141593 : ℝ) / 1000000) :=
    mul_lt_mul_of_pos_left hπ (by norm_num)
  have hfrac : (3 : ℝ) * π / Beta <
      ((3 : ℝ) * ((3141593 : ℝ) / 1000000)) / ((257 : ℝ) / 100) := by
    exact (div_lt_div_iff₀ hBpos (by norm_num : (0 : ℝ) < (257 : ℝ) / 100)).mpr
      (by nlinarith [hnum, hB, hBpos])
  have hbound : ((3 : ℝ) * ((3141593 : ℝ) / 1000000)) / ((257 : ℝ) / 100) ≤
      (367 : ℝ) / 100 := by norm_num
  have : m0 < (367 : ℝ) / 100 := by
    rw [m0_eq_three_pi_div_Beta]
    exact lt_of_lt_of_le hfrac hbound
  linarith

end LeanEhpD3.DeltaPrimeE
