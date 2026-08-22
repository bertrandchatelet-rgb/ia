import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.BetaBound
import LeanEhpD3.GammaBeta
import LeanEhpD3.DeltaPrime

set_option linter.unnecessarySimpa false
/-!
# Evaluation of `∫₀¹ w^{-7/6}(1-(1-w)^{-1/3}) dw`

Paper identity (Part VII §3): this regularised integral equals `-6 + 2 B(1/2,2/3)`,
which is `∫₁^∞ N`. Combined with `∫₀¹ N = 6 − B` this yields `∫₀^∞ N = B`.

The argument is elementary (no analytic continuation of Beta at negative parameters):

* Fubini on compact windows `[δ, 1−η]` against `g'`;
* the combination `3 J₅ − 5 Jₘ` is the derivative of
  `F(t) = 6(t^{5/6}−1)(1−t)^{-1/3}`;
* `∫₀¹ w^{-1/6} g(w) dw = 6/5 − B(5/6,2/3)` splits as a difference of
  convergent kernels.
-/

namespace LeanEhpD3.DeltaPrimeId

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound LeanEhpD3.GammaBeta LeanEhpD3.DeltaPrime

/-! ## The cancelled factor `g(w) = 1 − (1−w)^{-1/3}` -/

noncomputable def gFun (w : ℝ) : ℝ :=
  1 - (1 - w) ^ (-(1 : ℝ) / 3)

noncomputable def gderiv (w : ℝ) : ℝ :=
  -((1 : ℝ) / 3) * (1 - w) ^ (-(4 : ℝ) / 3)

noncomputable def tailIntegrand (w : ℝ) : ℝ :=
  w ^ (-(7 : ℝ) / 6) * gFun w

noncomputable def I56Integrand (w : ℝ) : ℝ :=
  w ^ (-(1 : ℝ) / 6) * gFun w

/-- Combined kernels of the Fubini inner integrals. -/
noncomputable def J5integrand (t : ℝ) : ℝ :=
  (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t ^ ((5 : ℝ) / 6))

noncomputable def Jmintegrand (t : ℝ) : ℝ :=
  (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t ^ (-(1 : ℝ) / 6))

noncomputable def J5 : ℝ := ∫ t in (0 : ℝ)..1, J5integrand t
noncomputable def Jm : ℝ := ∫ t in (0 : ℝ)..1, Jmintegrand t
noncomputable def I56 : ℝ := ∫ w in (0 : ℝ)..1, I56Integrand w
noncomputable def Itail : ℝ := ∫ w in (0 : ℝ)..1, tailIntegrand w

/-! ## Local derivative of `g` -/

theorem hasDerivAt_one_sub_rpow {w : ℝ} (hw : w < 1) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 3))
      ((1 / 3) * (1 - w) ^ (-(4 : ℝ) / 3)) w := by
  have h1w : 0 < 1 - w := by linarith
  have hconst :=
    Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (x := 1 - w)
      (Or.inl (ne_of_gt h1w))
  have hexp : -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 := by ring
  have hconst' :
      HasDerivAt (fun x : ℝ => x ^ (-(1 : ℝ) / 3))
        ((-(1 : ℝ) / 3) * (1 - w) ^ (-(4 : ℝ) / 3)) (1 - w) := by
    convert hconst using 2
    rw [hexp]
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w :=
    (hasDerivAt_id w).const_sub 1
  have := hconst'.scomp w hsub
  convert this using 1
  simp only [neg_smul, one_smul]
  ring

theorem hasDerivAt_gFun {w : ℝ} (hw : w < 1) :
    HasDerivAt gFun (gderiv w) w := by
  have h := (hasDerivAt_one_sub_rpow hw).const_sub 1
  -- `1 - f` has derivative `-f'`
  convert h using 1
  simp only [gderiv]
  ring

theorem gFun_zero : gFun 0 = 0 := by
  simp only [gFun]
  rw [sub_zero, Real.one_rpow]
  ring

/-! ## Primitive `F(t) = 6(t^{5/6}−1)(1−t)^{-1/3}` -/

noncomputable def Fanti (t : ℝ) : ℝ :=
  6 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(1 : ℝ) / 3)

theorem hasDerivAt_rpow_five_sixths {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ ((5 : ℝ) / 6))
      (((5 : ℝ) / 6) * t ^ (-(1 : ℝ) / 6)) t := by
  have := Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 6) (x := t)
    (Or.inl (ne_of_gt ht))
  convert this using 1
  have : (5 : ℝ) / 6 - 1 = -(1 : ℝ) / 6 := by ring
  rw [this]

theorem hasDerivAt_Fanti {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt Fanti
      (5 * t ^ (-(1 : ℝ) / 6) * (1 - t) ^ (-(1 : ℝ) / 3) +
        2 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(4 : ℝ) / 3)) t := by
  have hu : HasDerivAt (fun x : ℝ => x ^ ((5 : ℝ) / 6) - 1)
      (((5 : ℝ) / 6) * t ^ (-(1 : ℝ) / 6)) t :=
    (hasDerivAt_rpow_five_sixths ht0).sub_const 1
  have hv := hasDerivAt_one_sub_rpow ht1
  have hmul := hu.mul hv
  have h6 := hmul.const_mul 6
  have hF : Fanti = fun y =>
      6 * ((y ^ ((5 : ℝ) / 6) - 1) * (1 - y) ^ (-(1 : ℝ) / 3)) := by
    funext y; simp only [Fanti]; ring
  rw [hF]
  convert h6 using 1
  ring

theorem two_sixth_le_two : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
  have : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rwa [Real.rpow_one] at this

theorem half_neg_sixth :
    ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 6) = (2 : ℝ) ^ ((1 : ℝ) / 6) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 6) =
      (1 : ℝ) ^ (-(1 : ℝ) / 6) / (2 : ℝ) ^ (-(1 : ℝ) / 6) :=
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt h2) _
  rw [h1, Real.one_rpow]
  have hne : (2 : ℝ) ^ (-(1 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos h2 _)
  field_simp [hne]
  rw [← Real.rpow_add h2]
  norm_num

/-- `|F(1−η)| ≤ 10 η^{2/3}` for `η ∈ (0,1/2]`. -/
theorem Fanti_one_small {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |Fanti (1 - η)| ≤ 10 * η ^ ((2 : ℝ) / 3) := by
  have hpos : 0 < 1 - η := by linarith
  let f : ℝ → ℝ := fun x => x ^ ((5 : ℝ) / 6)
  let f' : ℝ → ℝ := fun x => ((5 : ℝ) / 6) * x ^ (-(1 : ℝ) / 6)
  have hcont : ContinuousOn f (Icc (1 - η) 1) :=
    ContinuousOn.rpow_const continuousOn_id
      (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le hpos hx.1)))
  have hderiv : ∀ x ∈ Ioo (1 - η) 1, HasDerivAt f (f' x) x := by
    intro x hx
    exact hasDerivAt_rpow_five_sixths (lt_trans hpos hx.1)
  obtain ⟨ξ, hξI, hξ⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : 1 - η < 1) hcont hderiv
  have hlen : (1 : ℝ) - (1 - η) = η := by ring
  have hMVT : f 1 - f (1 - η) = f' ξ * η := by
    have hne : η ≠ 0 := ne_of_gt hη
    rw [hξ, hlen]
    field_simp [hne]
  have h1 : (1 : ℝ) ^ ((5 : ℝ) / 6) = 1 := Real.one_rpow _
  have hrew : (1 - η) ^ ((5 : ℝ) / 6) - 1 =
      -η * ((5 : ℝ) / 6) * ξ ^ (-(1 : ℝ) / 6) := by
    simp only [f, f'] at hMVT
    linarith [h1]
  have hξpos : 0 < ξ := lt_trans hpos hξI.1
  have hηpow : η * η ^ (-(1 : ℝ) / 3) = η ^ ((2 : ℝ) / 3) := by
    have : (1 : ℝ) + (-(1 : ℝ) / 3) = (2 : ℝ) / 3 := by ring
    nth_rw 1 [← Real.rpow_one η]
    rw [← Real.rpow_add hη, this]
  have hF : Fanti (1 - η) =
      -5 * η ^ ((2 : ℝ) / 3) * ξ ^ (-(1 : ℝ) / 6) := by
    simp only [Fanti, sub_sub_cancel]
    rw [hrew]
    have : 6 * (-η * ((5 : ℝ) / 6) * ξ ^ (-(1 : ℝ) / 6)) *
        η ^ (-(1 : ℝ) / 3) =
        -5 * (η * η ^ (-(1 : ℝ) / 3)) * ξ ^ (-(1 : ℝ) / 6) := by ring
    rw [this, hηpow]
  have hxi : ξ ^ (-(1 : ℝ) / 6) ≤ (2 : ℝ) ^ ((1 : ℝ) / 6) := by
    have hhalf : (1 : ℝ) / 2 ≤ ξ := by linarith [hξI.1, hη1]
    have :=
      Real.rpow_le_rpow_of_exponent_nonpos (z := -(1 : ℝ) / 6)
        (by norm_num : (0 : ℝ) < 1 / 2) hhalf (by norm_num)
    rwa [half_neg_sixth] at this
  have hxi2 : ξ ^ (-(1 : ℝ) / 6) ≤ 2 := le_trans hxi two_sixth_le_two
  have hηp : 0 ≤ η ^ ((2 : ℝ) / 3) := (Real.rpow_pos_of_pos hη _).le
  have hξp : 0 ≤ ξ ^ (-(1 : ℝ) / 6) := (Real.rpow_pos_of_pos hξpos _).le
  rw [hF, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
    abs_of_nonneg hηp, abs_of_nonneg hξp]
  nlinarith [hηp, hξp, hxi2]

/-- Window identity: `∫_δ^{1-η} F' = F(1−η) − F(δ)`. -/
theorem integral_Fanti_window {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    (∫ t in δ..(1 - η),
        5 * t ^ (-(1 : ℝ) / 6) * (1 - t) ^ (-(1 : ℝ) / 3) +
          2 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(4 : ℝ) / 3)) =
      Fanti (1 - η) - Fanti δ := by
  have hδη : δ < 1 - η := by linarith
  have h1η : 1 - η < 1 := by linarith
  have hcont : ContinuousOn
      (fun t : ℝ =>
        5 * t ^ (-(1 : ℝ) / 6) * (1 - t) ^ (-(1 : ℝ) / 3) +
          2 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(4 : ℝ) / 3))
      (uIcc δ (1 - η)) := by
    rw [uIcc_of_le hδη.le]
    apply ContinuousOn.add
    · exact (continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hδ ht.1)))).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht =>
          Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))
    · exact (continuousOn_const.mul
        ((ContinuousOn.rpow_const continuousOn_id fun t ht =>
            Or.inl (ne_of_gt (lt_of_lt_of_le hδ ht.1))).sub
          continuousOn_const)).mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht =>
          Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))
  have hderiv : ∀ t ∈ Ioo δ (1 - η),
      HasDerivAt Fanti
        (5 * t ^ (-(1 : ℝ) / 6) * (1 - t) ^ (-(1 : ℝ) / 3) +
          2 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(4 : ℝ) / 3)) t := by
    intro t ht
    exact hasDerivAt_Fanti (lt_trans hδ ht.1) (lt_trans ht.2 h1η)
  have hFcont : ContinuousOn Fanti (Icc δ (1 - η)) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul continuousOn_const
      exact (ContinuousOn.rpow_const continuousOn_id
        (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hδ ht.1)))).sub
        continuousOn_const
    · apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      intro t ht
      exact Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδη.le hFcont
    hderiv hcont.intervalIntegrable

/-! ## `I₅₆ = 6/5 − B(5/6,2/3)` -/

theorem I56Integrand_eq {w : ℝ} (_hw0 : 0 ≤ w) (_hw1 : w ≤ 1) :
    I56Integrand w = w ^ (-(1 : ℝ) / 6) - betaFun56 w := by
  simp only [I56Integrand, gFun, betaFun56, mul_sub, mul_one]

theorem intervalIntegrable_rpow_neg_sixth :
    IntervalIntegrable (fun w : ℝ => w ^ (-(1 : ℝ) / 6)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 6)

theorem integral_rpow_neg_sixth :
    (∫ w in (0 : ℝ)..1, w ^ (-(1 : ℝ) / 6)) = (6 : ℝ) / 5 := by
  have h := integral_rpow (r := -(1 : ℝ) / 6) (a := (0 : ℝ)) (b := (1 : ℝ))
    (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 6))
  have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 6 + 1) = 0 := by
    have : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have h1 : (1 : ℝ) ^ (-(1 : ℝ) / 6 + 1) = 1 := by
    have : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
    rw [this, Real.one_rpow]
  have hden : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
  rw [h, h0, h1, hden]
  ring

theorem intervalIntegrable_I56 :
    IntervalIntegrable I56Integrand volume 0 1 := by
  have hdiff :
      IntervalIntegrable (fun w : ℝ => w ^ (-(1 : ℝ) / 6) - betaFun56 w)
        volume 0 1 :=
    intervalIntegrable_rpow_neg_sixth.sub intble56
  refine hdiff.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro x hx
  have hxI : x ∈ Ioc (0 : ℝ) 1 := by
    rwa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  exact (I56Integrand_eq (le_of_lt hxI.1) hxI.2).symm

/-- `∫₀¹ w^{-1/6}(1-(1-w)^{-1/3}) dw = 6/5 − B(5/6,2/3)`. -/
theorem I56_eq : I56 = (6 : ℝ) / 5 - B56 := by
  have hcongr : ∀ x ∈ uIcc (0 : ℝ) 1, I56Integrand x =
      x ^ (-(1 : ℝ) / 6) - betaFun56 x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact I56Integrand_eq hx.1 hx.2
  simp only [I56]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub intervalIntegrable_rpow_neg_sixth intble56,
    integral_rpow_neg_sixth]
  rfl

/-- Compact form of `F'` used against the Fubini kernels. -/
theorem Fderiv_eq_Jcombo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    5 * t ^ (-(1 : ℝ) / 6) * (1 - t) ^ (-(1 : ℝ) / 3) +
        2 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(4 : ℝ) / 3) =
      3 * J5integrand t - 5 * Jmintegrand t := by
  have h1t : 0 < 1 - t := by linarith
  have hexp : (1 - t) ^ (-(1 : ℝ) / 3) =
      (1 - t) * (1 - t) ^ (-(4 : ℝ) / 3) := by
    have hsum : (1 : ℝ) + (-(4 : ℝ) / 3) = -(1 : ℝ) / 3 := by ring
    rw [← hsum, Real.rpow_add h1t, Real.rpow_one]
  have htpow : t ^ (-(1 : ℝ) / 6) * t = t ^ ((5 : ℝ) / 6) := by
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]
    ring
  simp only [J5integrand, Jmintegrand]
  rw [hexp, ← htpow]
  ring

/-! ## Triangle Fubini on a compact square -/

theorem integrableOn_triangle {a b : ℝ} {G : ℝ → ℝ → ℝ} (_hab : a ≤ b)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    IntegrableOn (fun p : ℝ × ℝ => if p.1 ≤ p.2 then G p.1 p.2 else 0)
      (Icc a b ×ˢ Icc a b) volume := by
  have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hGi : IntegrableOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc a b ×ˢ Icc a b) volume :=
    hG.integrableOn_compact hK
  have heq : (fun p : ℝ × ℝ => if p.1 ≤ p.2 then G p.1 p.2 else 0) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => G p.1 p.2) := by
    ext p; by_cases h : p.1 ≤ p.2 <;> simp [Set.indicator, h]
  rw [heq]
  exact hGi.indicator (isClosed_le continuous_fst continuous_snd).measurableSet

theorem triangle_slice_fst {a b t : ℝ} (ht : t ∈ Icc a b) :
    Icc a b ∩ Ici t = Icc t b := by
  ext w
  simp only [mem_inter_iff, mem_Icc, mem_Ici]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨le_trans ht.1 h.1, h.2⟩, h.1⟩⟩

theorem triangle_slice_snd {a b w : ℝ} (hw : w ∈ Icc a b) :
    Icc a b ∩ Iic w = Icc a w := by
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_Iic]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hw.2⟩, h.2⟩⟩

theorem intervalIntegral_eq_setIntegral_Icc {x y : ℝ} (hxy : x ≤ y) (f : ℝ → ℝ) :
    (∫ t in x..y, f t) = ∫ t in Icc x y, f t := by
  rw [intervalIntegral.integral_of_le hxy,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]

/-- Fubini on the triangle `a ≤ t ≤ w ≤ b`. -/
theorem triangle_fubini {a b : ℝ} {G : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    (∫ w in a..b, ∫ t in a..w, G t w) =
      ∫ t in a..b, ∫ w in t..b, G t w := by
  set S := Icc a b
  set H : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then G p.1 p.2 else 0
  have hH : IntegrableOn H (S ×ˢ S) volume := integrableOn_triangle hab hG
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  have hprod : ∫ p in S ×ˢ S, H p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫ t in S, ∫ w in S, H (t, w) :=
    setIntegral_prod H (by rw [← hvol]; exact hH)
  have hsymm : ∫ p in S ×ˢ S, H p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) =
      ∫ w in S, ∫ t in S, H (t, w) := by
    rw [← Measure.prod_restrict S S]
    exact integral_prod_symm (μ := volume.restrict S) (ν := volume.restrict S) H
      (by rw [Measure.prod_restrict, ← hvol]; exact hH)
  have hfst : ∀ t ∈ S,
      (∫ w in S, H (t, w)) = ∫ w in Icc t b, G t w := by
    intro t ht
    have heq : (fun w : ℝ => H (t, w)) = (Ici t).indicator (G t) := by
      ext w; by_cases h : t ≤ w <;> simp [H, Set.indicator, h]
    rw [heq, setIntegral_indicator measurableSet_Ici, triangle_slice_fst ht]
  have hsnd : ∀ w ∈ S,
      (∫ t in S, H (t, w)) = ∫ t in Icc a w, G t w := by
    intro w hw
    have heq : (fun t : ℝ => H (t, w)) = (Iic w).indicator (fun t => G t w) := by
      ext t; by_cases h : t ≤ w <;> simp [H, Set.indicator, h]
    rw [heq, setIntegral_indicator measurableSet_Iic, triangle_slice_snd hw]
  have hleft :
      (∫ w in S, ∫ t in S, H (t, w)) = ∫ w in a..b, ∫ t in a..w, G t w := by
    rw [intervalIntegral_eq_setIntegral_Icc hab]
    refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    rw [hsnd w hw, intervalIntegral_eq_setIntegral_Icc hw.1]
  have hright :
      (∫ t in S, ∫ w in S, H (t, w)) = ∫ t in a..b, ∫ w in t..b, G t w := by
    rw [intervalIntegral_eq_setIntegral_Icc hab]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    rw [hfst t ht, intervalIntegral_eq_setIntegral_Icc ht.2]
  calc
    (∫ w in a..b, ∫ t in a..w, G t w) = ∫ w in S, ∫ t in S, H (t, w) := hleft.symm
    _ = ∫ t in S, ∫ w in S, H (t, w) := by rw [← hsymm, hprod]
    _ = ∫ t in a..b, ∫ w in t..b, G t w := hright

/-! ## Window FTC for `g` -/

theorem gFun_ftc {δ w : ℝ} (_hδ : 0 < δ) (hdw : δ ≤ w) (hw : w < 1) :
    (∫ t in δ..w, gderiv t) = gFun w - gFun δ := by
  have hcont : ContinuousOn gFun (Icc δ w) := by
    unfold gFun
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro t ht
    exact Or.inl (by linarith [ht.2, hw] : (1 : ℝ) - t ≠ 0)
  have hderiv : ∀ t ∈ Ioo δ w, HasDerivAt gFun (gderiv t) t := by
    intro t ht
    exact hasDerivAt_gFun (lt_trans ht.2 hw)
  have hg' : IntervalIntegrable gderiv volume δ w := by
    have hcc : ContinuousOn gderiv (uIcc δ w) := by
      rw [uIcc_of_le hdw]
      unfold gderiv
      exact continuousOn_const.mul
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht =>
          Or.inl (by linarith [ht.2, hw] : (1 : ℝ) - t ≠ 0))
    exact hcc.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdw hcont hderiv hg'

theorem cont_G_pow {δ η p : ℝ} (hδ : 0 < δ) (_hη : 0 < η) (_h : δ + η < 1)
    (_hδη : δ ≤ 1 - η) :
    ContinuousOn (fun q : ℝ × ℝ => gderiv q.1 * q.2 ^ p)
      (Icc δ (1 - η) ×ˢ Icc δ (1 - η)) := by
  apply ContinuousOn.mul
  · unfold gderiv
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const (continuousOn_const.sub continuous_fst.continuousOn)
        fun q hq => Or.inl (by linarith [hq.1.2] : (1 : ℝ) - q.1 ≠ 0))
  · exact ContinuousOn.rpow_const continuous_snd.continuousOn fun q hq =>
      Or.inl (ne_of_gt (lt_of_lt_of_le hδ hq.2.1))

theorem integral_inner_rpow_neg_sixth {t c : ℝ} (ht0 : 0 < t) (htc : t ≤ c) :
    (∫ w in t..c, w ^ (-(1 : ℝ) / 6)) =
      (6 / 5) * (c ^ ((5 : ℝ) / 6) - t ^ ((5 : ℝ) / 6)) := by
  have h0 : (0 : ℝ) ∉ uIcc t c := by
    rw [uIcc_of_le htc]
    intro hx
    linarith [hx.1, ht0]
  have h := integral_rpow (r := -(1 : ℝ) / 6) (a := t) (b := c)
    (Or.inr ⟨by norm_num, h0⟩)
  have hden : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
  rw [h, hden]
  have hne : (5 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

theorem integral_inner_rpow_neg_seven {t c : ℝ} (ht0 : 0 < t) (htc : t ≤ c) :
    (∫ w in t..c, w ^ (-(7 : ℝ) / 6)) =
      (6 : ℝ) * (t ^ (-(1 : ℝ) / 6) - c ^ (-(1 : ℝ) / 6)) := by
  have h0 : (0 : ℝ) ∉ uIcc t c := by
    rw [uIcc_of_le htc]
    intro hx
    linarith [hx.1, ht0]
  have h := integral_rpow (r := -(7 : ℝ) / 6) (a := t) (b := c)
    (Or.inr ⟨by norm_num, h0⟩)
  have hden : -(7 : ℝ) / 6 + 1 = -(1 : ℝ) / 6 := by ring
  rw [h, hden]
  have hne : (6 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

/-! ## Window evaluations of `I₅₆` and `I_tail` -/

noncomputable def I56window (δ η : ℝ) : ℝ :=
  ∫ w in δ..(1 - η), I56Integrand w

noncomputable def Itailwindow (δ η : ℝ) : ℝ :=
  ∫ w in δ..(1 - η), tailIntegrand w

theorem cont_gFun_window {δ η : ℝ} (_hδ : 0 < δ) (_hη : 0 < η) (_h : δ + η < 1) :
    ContinuousOn gFun (Icc δ (1 - η)) := by
  unfold gFun
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
  intro t ht
  exact Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)

theorem I56_window_eq {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    I56window δ η =
      gFun δ * (∫ w in δ..(1 - η), w ^ (-(1 : ℝ) / 6)) +
        ∫ t in δ..(1 - η),
          gderiv t * (∫ w in t..(1 - η), w ^ (-(1 : ℝ) / 6)) := by
  have hδη : δ ≤ 1 - η := by linarith
  have h1η : 1 - η < 1 := by linarith
  have hclosed : ∀ w ∈ uIcc δ (1 - η),
      ∫ t in δ..w, gderiv t * w ^ (-(1 : ℝ) / 6) =
        w ^ (-(1 : ℝ) / 6) * (gFun w - gFun δ) := by
    intro w hw
    rw [uIcc_of_le hδη] at hw
    have hmul := intervalIntegral.integral_mul_const (w ^ (-(1 : ℝ) / 6)) gderiv
      (a := δ) (b := w) (μ := volume)
    rw [hmul, gFun_ftc hδ hw.1 (lt_of_le_of_lt hw.2 h1η)]
    ring
  have hcongr : ∀ w ∈ uIcc δ (1 - η),
      I56Integrand w =
        w ^ (-(1 : ℝ) / 6) * gFun δ +
          ∫ t in δ..w, gderiv t * w ^ (-(1 : ℝ) / 6) := by
    intro w hw
    rw [hclosed w hw]
    rw [uIcc_of_le hδη] at hw
    simp only [I56Integrand]
    ring
  have hrpow : ContinuousOn (fun w : ℝ => w ^ (-(1 : ℝ) / 6)) (uIcc δ (1 - η)) := by
    rw [uIcc_of_le hδη]
    exact ContinuousOn.rpow_const continuousOn_id fun w hw =>
      Or.inl (ne_of_gt (lt_of_lt_of_le hδ hw.1))
  have hint1 : IntervalIntegrable
      (fun w : ℝ => w ^ (-(1 : ℝ) / 6) * gFun δ) volume δ (1 - η) :=
    (hrpow.intervalIntegrable).mul_const _
  have hint2 : IntervalIntegrable
      (fun w : ℝ => ∫ t in δ..w, gderiv t * w ^ (-(1 : ℝ) / 6)) volume δ (1 - η) := by
    have hc : ContinuousOn
        (fun w : ℝ => w ^ (-(1 : ℝ) / 6) * (gFun w - gFun δ)) (uIcc δ (1 - η)) := by
      rw [uIcc_of_le hδη]
      exact (ContinuousOn.rpow_const continuousOn_id fun w hw =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hδ hw.1))).mul
        ((cont_gFun_window hδ hη h).sub continuousOn_const)
    refine (hc.congr ?_).intervalIntegrable
    intro w hw
    exact hclosed w hw
  have hGcont := cont_G_pow (p := -(1 : ℝ) / 6) hδ hη h hδη
  have hfub := triangle_fubini (G := fun t w => gderiv t * w ^ (-(1 : ℝ) / 6)) hδη hGcont
  have hsplit :
      (∫ w in δ..(1 - η), I56Integrand w) =
        (∫ w in δ..(1 - η), w ^ (-(1 : ℝ) / 6) * gFun δ) +
          ∫ w in δ..(1 - η), ∫ t in δ..w, gderiv t * w ^ (-(1 : ℝ) / 6) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint1 hint2]
  have hconst :
      (∫ w in δ..(1 - η), w ^ (-(1 : ℝ) / 6) * gFun δ) =
        gFun δ * ∫ w in δ..(1 - η), w ^ (-(1 : ℝ) / 6) := by
    rw [mul_comm]
    simpa [mul_comm] using
      (intervalIntegral.integral_const_mul (gFun δ)
        (fun w : ℝ => w ^ (-(1 : ℝ) / 6)) (a := δ) (b := 1 - η) (μ := volume))
  have hinner :
      (∫ t in δ..(1 - η), ∫ w in t..(1 - η), gderiv t * w ^ (-(1 : ℝ) / 6)) =
        ∫ t in δ..(1 - η), gderiv t * ∫ w in t..(1 - η), w ^ (-(1 : ℝ) / 6) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hδη] at ht
    exact intervalIntegral.integral_const_mul (gderiv t)
      (fun w : ℝ => w ^ (-(1 : ℝ) / 6)) (a := t) (b := 1 - η) (μ := volume)
  simp only [I56window]
  rw [hsplit, hconst, hfub, hinner]

theorem Itail_window_eq {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    Itailwindow δ η =
      gFun δ * (∫ w in δ..(1 - η), w ^ (-(7 : ℝ) / 6)) +
        ∫ t in δ..(1 - η),
          gderiv t * (∫ w in t..(1 - η), w ^ (-(7 : ℝ) / 6)) := by
  have hδη : δ ≤ 1 - η := by linarith
  have h1η : 1 - η < 1 := by linarith
  have hclosed : ∀ w ∈ uIcc δ (1 - η),
      ∫ t in δ..w, gderiv t * w ^ (-(7 : ℝ) / 6) =
        w ^ (-(7 : ℝ) / 6) * (gFun w - gFun δ) := by
    intro w hw
    rw [uIcc_of_le hδη] at hw
    have hmul := intervalIntegral.integral_mul_const (w ^ (-(7 : ℝ) / 6)) gderiv
      (a := δ) (b := w) (μ := volume)
    rw [hmul, gFun_ftc hδ hw.1 (lt_of_le_of_lt hw.2 h1η)]
    ring
  have hcongr : ∀ w ∈ uIcc δ (1 - η),
      tailIntegrand w =
        w ^ (-(7 : ℝ) / 6) * gFun δ +
          ∫ t in δ..w, gderiv t * w ^ (-(7 : ℝ) / 6) := by
    intro w hw
    rw [hclosed w hw]
    simp only [tailIntegrand]
    ring
  have hrpow : ContinuousOn (fun w : ℝ => w ^ (-(7 : ℝ) / 6)) (uIcc δ (1 - η)) := by
    rw [uIcc_of_le hδη]
    exact ContinuousOn.rpow_const continuousOn_id fun w hw =>
      Or.inl (ne_of_gt (lt_of_lt_of_le hδ hw.1))
  have hint1 : IntervalIntegrable
      (fun w : ℝ => w ^ (-(7 : ℝ) / 6) * gFun δ) volume δ (1 - η) :=
    (hrpow.intervalIntegrable).mul_const _
  have hint2 : IntervalIntegrable
      (fun w : ℝ => ∫ t in δ..w, gderiv t * w ^ (-(7 : ℝ) / 6)) volume δ (1 - η) := by
    have hc : ContinuousOn
        (fun w : ℝ => w ^ (-(7 : ℝ) / 6) * (gFun w - gFun δ)) (uIcc δ (1 - η)) := by
      rw [uIcc_of_le hδη]
      exact (ContinuousOn.rpow_const continuousOn_id fun w hw =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hδ hw.1))).mul
        ((cont_gFun_window hδ hη h).sub continuousOn_const)
    refine (hc.congr ?_).intervalIntegrable
    intro w hw
    exact hclosed w hw
  have hGcont := cont_G_pow (p := -(7 : ℝ) / 6) hδ hη h hδη
  have hfub := triangle_fubini (G := fun t w => gderiv t * w ^ (-(7 : ℝ) / 6)) hδη hGcont
  have hsplit :
      (∫ w in δ..(1 - η), tailIntegrand w) =
        (∫ w in δ..(1 - η), w ^ (-(7 : ℝ) / 6) * gFun δ) +
          ∫ w in δ..(1 - η), ∫ t in δ..w, gderiv t * w ^ (-(7 : ℝ) / 6) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint1 hint2]
  have hconst :
      (∫ w in δ..(1 - η), w ^ (-(7 : ℝ) / 6) * gFun δ) =
        gFun δ * ∫ w in δ..(1 - η), w ^ (-(7 : ℝ) / 6) := by
    rw [mul_comm]
    simpa [mul_comm] using
      (intervalIntegral.integral_const_mul (gFun δ)
        (fun w : ℝ => w ^ (-(7 : ℝ) / 6)) (a := δ) (b := 1 - η) (μ := volume))
  have hinner :
      (∫ t in δ..(1 - η), ∫ w in t..(1 - η), gderiv t * w ^ (-(7 : ℝ) / 6)) =
        ∫ t in δ..(1 - η), gderiv t * ∫ w in t..(1 - η), w ^ (-(7 : ℝ) / 6) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hδη] at ht
    exact intervalIntegral.integral_const_mul (gderiv t)
      (fun w : ℝ => w ^ (-(7 : ℝ) / 6)) (a := t) (b := 1 - η) (μ := volume)
  simp only [Itailwindow]
  rw [hsplit, hconst, hfub, hinner]

end LeanEhpD3.DeltaPrimeId
