import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaChart
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaOmega
import LeanEhpD3.Geometric
import LeanEhpD3.LambdaQuad
import LeanEhpD3.TheoremZ
import LeanEhpD3.WeightMono
import LeanEhpD3.ZoneBound

/-!
# Jacobian of Theorem Z: `∫ Φ(z(φ)) dφ = 2 κ Iover`
-/

namespace LeanEhpD3.CoareaJac

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.Coarea LeanEhpD3.CoareaCardano LeanEhpD3.CoareaChart
open LeanEhpD3.CoareaFiber LeanEhpD3.CoareaHead
open LeanEhpD3.CoareaOmega LeanEhpD3.Geometric
open LeanEhpD3.LambdaQuad LeanEhpD3.TheoremZ LeanEhpD3.WeightMono
open LeanEhpD3.ZoneBound

/-! ## Chart coordinate `z = |x−ε|/κ²` -/

noncomputable def zPlusChart (p : RealNorm) (φ : ℝ) : ℝ :=
  (xChart φ - p.ε) / p.κ ^ 2

noncomputable def zMinusChart (p : RealNorm) (φ : ℝ) : ℝ :=
  (p.ε - xChart φ) / p.κ ^ 2

noncomputable def zChart (p : RealNorm) (φ : ℝ) : ℝ :=
  |xChart φ - p.ε| / p.κ ^ 2

theorem zOf_eq_Omega_div_four {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : PiC p φ ≠ 0) :
    zOf (gOf p φ) = Omega p φ / 4 := by
  have hΩpos : 0 < Omega p φ := Omega_pos hpκ (PiAbs_pos_of_PiC hPi)
  have hgΩ := gOf_eq_Omega hpκ hPi
  have hg : 0 < gOf p φ := by
    rw [hgΩ]; exact Real.rpow_pos_of_pos hΩpos _
  have hg3 : gOf p φ ^ 3 = (Omega p φ)⁻¹ := by
    rw [hgΩ, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hΩpos)]
    norm_num
    rw [Real.rpow_neg (le_of_lt hΩpos), Real.rpow_one]
  have hne : (4 : ℝ) * gOf p φ ^ 3 ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (pow_pos hg 3))
  simp only [zOf]
  rw [hg3]
  field_simp [ne_of_gt hΩpos, hne]

theorem zOf_eq_zChart {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : PiC p φ ≠ 0) :
    zOf (gOf p φ) = zChart p φ := by
  have hz := zOf_eq_Omega_div_four hpκ hPi
  have hΩ := Omega_eq_four_z (p := p) (φ := φ)
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  simp only [zChart, hz, hΩ]
  field_simp [hκ2]
  ring

/-! ## Algebra of the `Iover` integrands -/

theorem two_what (p : RealNorm) (z : ℝ) :
    2 * what p.β₀ z =
      (WeightMono.Pplus p.β₀ z) ^ (-((1 : ℝ) / 2)) +
        (WeightMono.Pminus p.β₀ z) ^ (-((1 : ℝ) / 2)) := by
  simp only [what]
  ring

theorem ibPlus_eq_Phi_over (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz0 : 0 < z) (hz : z < p.zPlus hε) :
    ibPlus p hε z = PhiB z / √(Pplus p.β₀ p.κ z) := by
  have h := intgPlus_eq p hε hz0 hz
  have hzne : z ≠ 0 := ne_of_gt hz0
  have hPpos : 0 < √(Pplus p.β₀ p.κ z) :=
    Real.sqrt_pos.mpr (Pplus_pos_lt_zPlus p hε hz0.le hz)
  simp only [ibPlus, invZsqrtP, Pquad_eq_Pplus] at h ⊢
  rw [h, mul_assoc]
  have hcancel : z * (1 / (z * √(Pplus p.β₀ p.κ z))) =
      1 / √(Pplus p.β₀ p.κ z) := by
    field_simp [hzne, ne_of_gt hPpos]
  rw [hcancel, mul_one_div]

theorem ibMinus_eq_Phi_over (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z < p.zMinus) :
    ibMinus p z = PhiB z / √(Pminus p.β₀ p.κ z) := by
  have h := intgMinus_eq p hz0 hz
  have hzne : z ≠ 0 := ne_of_gt hz0
  have hP : Pquad (-p.β₀) p.κ z = TheoremZ.Pminus p.β₀ p.κ z := by
    simp only [Pquad, TheoremZ.Pminus]; ring
  have hMpos : 0 < √(TheoremZ.Pminus p.β₀ p.κ z) :=
    Real.sqrt_pos.mpr (Pminus_pos_lt_zMinus p hz0.le hz)
  simp only [ibMinus, invZsqrtP] at h ⊢
  rw [h, hP, mul_assoc]
  have hcancel : z * (1 / (z * √(TheoremZ.Pminus p.β₀ p.κ z))) =
      1 / √(TheoremZ.Pminus p.β₀ p.κ z) := by
    field_simp [hzne, ne_of_gt hMpos]
  rw [hcancel, mul_one_div]

theorem PhiA_over_what (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    PhiA z * (2 * what p.β₀ z) =
      PhiA z / √(Pplus p.β₀ p.κ z) + PhiA z / √(Pminus p.β₀ p.κ z) := by
  have hW := two_what p z
  have hPp : WeightMono.Pplus p.β₀ z = Pplus p.β₀ p.κ z := Pplus_eq p z
  have hPm : WeightMono.Pminus p.β₀ z = Pminus p.β₀ p.κ z := Pminus_eq p z
  have hPpos := Pplus_pos_icc p.beta0_nonneg p.beta0_le_one hz0.le hz
  have hMpos := Pminus_pos_icc p.beta0_nonneg p.beta0_le_one hz0.le hz
  have h1 : (WeightMono.Pplus p.β₀ z) ^ (-((1 : ℝ) / 2)) =
      1 / √(Pplus p.β₀ p.κ z) := by
    rw [hPp, rpow_neg_half_of_pos]
    rw [← hPp]; exact hPpos
  have h2 : (WeightMono.Pminus p.β₀ z) ^ (-((1 : ℝ) / 2)) =
      1 / √(Pminus p.β₀ p.κ z) := by
    rw [hPm, rpow_neg_half_of_pos]
    rw [← hPm]; exact hMpos
  rw [hW, h1, h2]
  ring

noncomputable def phiOverPlus (p : RealNorm) (z : ℝ) : ℝ :=
  Phi z / √(Pplus p.β₀ p.κ z)

noncomputable def phiOverMinus (p : RealNorm) (z : ℝ) : ℝ :=
  Phi z / √(Pminus p.β₀ p.κ z)

/-! ## Pointwise jacobian on the plus / minus branches -/

theorem hasDerivAt_zPlusChart (p : RealNorm) (hpκ : 0 < p.κ) (φ : ℝ) :
    HasDerivAt (zPlusChart p) (-Real.sin φ / (2 * p.κ ^ 2)) φ := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hf : zPlusChart p = fun y => (xChart y - p.ε) * (p.κ ^ 2)⁻¹ := by
    funext t; simp [zPlusChart, div_eq_mul_inv]
  have hd : -Real.sin φ / (2 * p.κ ^ 2) = -Real.sin φ / 2 * (p.κ ^ 2)⁻¹ := by
    field_simp [hκ2]
  rw [hf, hd]
  exact ((hasDerivAt_xChart φ).sub_const p.ε).mul_const _

theorem hasDerivAt_zMinusChart (p : RealNorm) (hpκ : 0 < p.κ) (φ : ℝ) :
    HasDerivAt (zMinusChart p) (Real.sin φ / (2 * p.κ ^ 2)) φ := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hf : zMinusChart p = fun y => (p.ε - xChart y) * (p.κ ^ 2)⁻¹ := by
    funext t; simp [zMinusChart, div_eq_mul_inv]
  have hd : Real.sin φ / (2 * p.κ ^ 2) = Real.sin φ / 2 * (p.κ ^ 2)⁻¹ := by
    field_simp [hκ2]
  have hsub : HasDerivAt (fun t => p.ε - xChart t) (Real.sin φ / 2) φ := by
    convert (hasDerivAt_const φ p.ε).sub (hasDerivAt_xChart φ) using 1
    ring
  rw [hf, hd]
  exact hsub.mul_const _

theorem x_plus_of_zPlus (p : RealNorm) (hpκ : 0 < p.κ) (φ : ℝ) :
    p.ε + p.κ ^ 2 * zPlusChart p φ = xChart φ := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  simp only [zPlusChart]
  field_simp [hκ2]

theorem x_minus_of_zMinus (p : RealNorm) (hpκ : 0 < p.κ) (φ : ℝ) :
    p.ε - p.κ ^ 2 * zMinusChart p φ = xChart φ := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  simp only [zMinusChart]
  field_simp [hκ2]

theorem xChart_mem_unit {φ : ℝ} (_h0 : 0 ≤ φ) (_hπ : φ ≤ Real.pi) :
    0 ≤ xChart φ ∧ xChart φ ≤ 1 := by
  have hc0 : -1 ≤ Real.cos φ := Real.neg_one_le_cos _
  have hc1 : Real.cos φ ≤ 1 := Real.cos_le_one _
  constructor
  · simp only [xChart]; linarith [hc0]
  · simp only [xChart]; linarith [hc1]

theorem sin_eq_two_kappa_sqrtPplus {p : RealNorm} {φ : ℝ}
    (hpκ : 0 < p.κ) (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    Real.sin φ =
      2 * p.κ * √(Pplus p.β₀ p.κ (zPlusChart p φ)) := by
  have hsin := sin_eq_two_sqrt h0 hπ
  have hxrew := x_plus_of_zPlus p hpκ φ
  have hxid := x_plus_weight p (zPlusChart p φ)
  have hprod : xChart φ * (1 - xChart φ) =
      p.κ ^ 2 * Pplus p.β₀ p.κ (zPlusChart p φ) := by
    simpa [hxrew] using hxid
  have hxu := xChart_mem_unit h0 hπ
  have hsqrt :
      √(xChart φ * (1 - xChart φ)) =
        p.κ * √(Pplus p.β₀ p.κ (zPlusChart p φ)) := by
    have hnn : 0 ≤ p.κ ^ 2 := sq_nonneg _
    rw [hprod, Real.sqrt_mul hnn, Real.sqrt_sq (le_of_lt hpκ)]
  rw [hsin, hsqrt]
  ring

theorem sin_eq_two_kappa_sqrtPminus {p : RealNorm} {φ : ℝ}
    (hpκ : 0 < p.κ) (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    Real.sin φ =
      2 * p.κ * √(Pminus p.β₀ p.κ (zMinusChart p φ)) := by
  have hsin := sin_eq_two_sqrt h0 hπ
  have hxrew := x_minus_of_zMinus p hpκ φ
  have hxid := x_minus_weight p (zMinusChart p φ)
  have hprod : xChart φ * (1 - xChart φ) =
      p.κ ^ 2 * Pminus p.β₀ p.κ (zMinusChart p φ) := by
    simpa [hxrew] using hxid
  have hsqrt :
      √(xChart φ * (1 - xChart φ)) =
        p.κ * √(Pminus p.β₀ p.κ (zMinusChart p φ)) := by
    have hnn : 0 ≤ p.κ ^ 2 := sq_nonneg _
    rw [hprod, Real.sqrt_mul hnn, Real.sqrt_sq (le_of_lt hpκ)]
  rw [hsin, hsqrt]
  ring

/-- On the plus branch, `Φ(z(φ)) = −κ · (Φ/√P₊)(z) · z'`. -/
theorem Phi_fiber_plus {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (h0 : 0 < φ) (hπ : φ < Real.pi)
    (hP : 0 < Pplus p.β₀ p.κ (zPlusChart p φ)) :
    Phi (zPlusChart p φ) =
      - p.κ * phiOverPlus p (zPlusChart p φ) *
        (-Real.sin φ / (2 * p.κ ^ 2)) := by
  have hsin := sin_eq_two_kappa_sqrtPplus hpκ (le_of_lt h0) (le_of_lt hπ)
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hsq : 0 < √(Pplus p.β₀ p.κ (zPlusChart p φ)) :=
    Real.sqrt_pos.mpr hP
  simp only [phiOverPlus]
  rw [hsin]
  field_simp [hκ2, ne_of_gt hpκ, ne_of_gt hsq]
  ring

theorem zPlusChart_zero (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    zPlusChart p 0 = p.zPlus hε := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hx : xChart 0 = 1 := xChart_zero
  have hid : p.κ ^ 2 = p.ε * (1 - p.ε) := p.kappa_sq
  simp only [zPlusChart, RealNorm.zPlus, hx]
  field_simp [hκ2, ne_of_gt hε]
  rw [hid]
  ring

theorem zPlusChart_phiStar (p : RealNorm) (hε : 0 < p.ε) (hε1 : p.ε < 1) :
    zPlusChart p (phiStar p.ε) = 0 := by
  simp only [zPlusChart, xChart_phiStar hε.le hε1.le, sub_self, zero_div]

theorem zMinusChart_phiStar (p : RealNorm) (hε : 0 < p.ε) (hε1 : p.ε < 1) :
    zMinusChart p (phiStar p.ε) = 0 := by
  simp only [zMinusChart, xChart_phiStar hε.le hε1.le, sub_self, zero_div]

theorem zMinusChart_pi (p : RealNorm) (hpκ : 0 < p.κ) :
    zMinusChart p Real.pi = p.zMinus := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hx : xChart Real.pi = 0 := xChart_pi
  have hid : p.κ ^ 2 = p.ε * p.c := by
    have := p.kappa_sq
    simp only [RealNorm.c] at this ⊢
    simpa using this
  simp only [zMinusChart, RealNorm.zMinus, hx]
  field_simp [hκ2, ne_of_gt p.c_pos]
  rw [hid]

/-- On the minus branch, `Φ(z(φ)) = κ · (Φ/√P₋)(z) · z'`. -/
theorem Phi_fiber_minus {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (h0 : 0 < φ) (hπ : φ < Real.pi)
    (hP : 0 < TheoremZ.Pminus p.β₀ p.κ (zMinusChart p φ)) :
    Phi (zMinusChart p φ) =
      p.κ * phiOverMinus p (zMinusChart p φ) *
        (Real.sin φ / (2 * p.κ ^ 2)) := by
  have hsin := sin_eq_two_kappa_sqrtPminus hpκ (le_of_lt h0) (le_of_lt hπ)
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hsq : 0 < √(TheoremZ.Pminus p.β₀ p.κ (zMinusChart p φ)) :=
    Real.sqrt_pos.mpr hP
  simp only [phiOverMinus]
  rw [hsin]
  field_simp [hκ2, ne_of_gt hpκ, ne_of_gt hsq]
  ring

theorem hasDerivWithinAt_zPlusChart (p : RealNorm) (hpκ : 0 < p.κ) (φ : ℝ) :
    HasDerivWithinAt (zPlusChart p) (-Real.sin φ / (2 * p.κ ^ 2)) (Ioi φ) φ :=
  (hasDerivAt_zPlusChart p hpκ φ).hasDerivWithinAt

theorem hasDerivWithinAt_zMinusChart (p : RealNorm) (hpκ : 0 < p.κ) (φ : ℝ) :
    HasDerivWithinAt (zMinusChart p) (Real.sin φ / (2 * p.κ ^ 2)) (Ioi φ) φ :=
  (hasDerivAt_zMinusChart p hpκ φ).hasDerivWithinAt

theorem eps_lt_one (p : RealNorm) : p.ε < 1 :=
  lt_of_le_of_lt p.eps_le_half (by norm_num)

theorem one_sub_eps_div_kappa_sq (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    (1 - p.ε) / p.κ ^ 2 = p.zPlus hε := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hid : p.κ ^ 2 = p.ε * (1 - p.ε) := p.kappa_sq
  simp only [RealNorm.zPlus]
  field_simp [hκ2, ne_of_gt hε]
  rw [hid]
  ring

theorem eps_div_kappa_sq (p : RealNorm) (hpκ : 0 < p.κ) :
    p.ε / p.κ ^ 2 = p.zMinus := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hid : p.κ ^ 2 = p.ε * p.c := by
    have := p.kappa_sq
    simp only [RealNorm.c] at this ⊢
    simpa using this
  simp only [RealNorm.zMinus]
  field_simp [hκ2, ne_of_gt p.c_pos]
  rw [hid]

/-! ## Zone-boundary angles `φ_A^{±}` -/

noncomputable def xAplus (p : RealNorm) : ℝ :=
  p.ε + (3 : ℝ) / 4 * p.κ ^ 2

noncomputable def xAminus (p : RealNorm) : ℝ :=
  p.ε - (3 : ℝ) / 4 * p.κ ^ 2

noncomputable def phiAplus (p : RealNorm) : ℝ :=
  phiStar (xAplus p)

noncomputable def phiAminus (p : RealNorm) : ℝ :=
  phiStar (xAminus p)

theorem xAplus_pos {p : RealNorm} (hε : 0 < p.ε) : 0 < xAplus p :=
  lt_of_lt_of_le hε (le_add_of_nonneg_right (by positivity))

theorem xAplus_lt_one (p : RealNorm) : xAplus p < 1 := by
  have hid : p.κ ^ 2 = p.ε * (1 - p.ε) := p.kappa_sq
  have hε1 : p.ε ≤ 1 := le_of_lt (eps_lt_one p)
  have hle : p.κ ^ 2 ≤ p.ε := by
    rw [hid]; nlinarith [p.eps_nonneg, hε1]
  have : xAplus p ≤ (7 : ℝ) / 4 * p.ε := by
    simp only [xAplus]
    nlinarith [hle]
  nlinarith [p.eps_le_half, this]

theorem xAplus_gt_eps {p : RealNorm} (hpκ : 0 < p.κ) : p.ε < xAplus p := by
  simp only [xAplus]
  nlinarith [sq_pos_of_pos hpκ]

theorem xAminus_pos {p : RealNorm} (hε : 0 < p.ε) : 0 < xAminus p := by
  have hid : p.κ ^ 2 = p.ε * (1 - p.ε) := p.kappa_sq
  have : xAminus p = p.ε * ((1 : ℝ) / 4 + (3 : ℝ) / 4 * p.ε) := by
    simp only [xAminus]
    rw [hid]
    ring
  rw [this]
  positivity

theorem xAminus_lt_eps {p : RealNorm} (hpκ : 0 < p.κ) : xAminus p < p.ε := by
  simp only [xAminus]
  nlinarith [sq_pos_of_pos hpκ]

theorem xAminus_lt_one (p : RealNorm) : xAminus p < 1 :=
  lt_of_le_of_lt (by simp only [xAminus]; nlinarith [sq_nonneg p.κ])
    (eps_lt_one p)

theorem xAminus_le_one (p : RealNorm) : xAminus p ≤ 1 :=
  le_of_lt (xAminus_lt_one p)

theorem xAplus_le_one (p : RealNorm) : xAplus p ≤ 1 :=
  le_of_lt (xAplus_lt_one p)

theorem phiAplus_mem {p : RealNorm} (hε : 0 < p.ε) :
    phiAplus p ∈ Ioo 0 Real.pi :=
  phiStar_mem (xAplus_pos hε) (xAplus_lt_one p)

theorem phiAminus_mem {p : RealNorm} (hε : 0 < p.ε) :
    phiAminus p ∈ Ioo 0 Real.pi :=
  phiStar_mem (xAminus_pos hε) (xAminus_lt_one p)

theorem phiAplus_lt_phiStar {p : RealNorm} (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    phiAplus p < phiStar p.ε :=
  phiStar_strictAnti hε.le (le_of_lt (xAplus_lt_one p)) (xAplus_gt_eps hpκ)

theorem phiStar_lt_phiAminus {p : RealNorm} (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    phiStar p.ε < phiAminus p :=
  phiStar_strictAnti (xAminus_pos hε).le (eps_lt_one p).le (xAminus_lt_eps hpκ)

theorem zPlusChart_phiAplus (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    zPlusChart p (phiAplus p) = (3 : ℝ) / 4 := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hx : xChart (phiAplus p) = xAplus p :=
    xChart_phiStar (le_of_lt (xAplus_pos hε)) (le_of_lt (xAplus_lt_one p))
  simp only [zPlusChart, hx, xAplus]
  field_simp [hκ2]
  ring

theorem zMinusChart_phiAminus (p : RealNorm) (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    zMinusChart p (phiAminus p) = (3 : ℝ) / 4 := by
  have hκ2 : p.κ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpκ)
  have hx : xChart (phiAminus p) = xAminus p :=
    xChart_phiStar (le_of_lt (xAminus_pos hε)) (le_of_lt (xAminus_lt_one p))
  simp only [zMinusChart, hx, xAminus]
  field_simp [hκ2]
  ring

/-! ## `zChart` vs the signed branches -/

theorem xChart_ge_eps_left {p : RealNorm} {φ : ℝ} (hε : 0 < p.ε)
    (h0 : 0 ≤ φ) (hφ : φ ≤ phiStar p.ε) :
    p.ε ≤ xChart φ := by
  have hε1 := eps_lt_one p
  have hπ : phiStar p.ε ≤ Real.pi := le_of_lt (phiStar_mem hε hε1).2
  have h := (xChart_strictAntiOn.antitoneOn)
    ⟨h0, le_trans hφ hπ⟩
    ⟨le_of_lt (phiStar_mem hε hε1).1, hπ⟩ hφ
  rwa [xChart_phiStar hε.le hε1.le] at h

theorem xChart_le_eps_right {p : RealNorm} {φ : ℝ} (hε : 0 < p.ε)
    (hφ : phiStar p.ε ≤ φ) (hπ : φ ≤ Real.pi) :
    xChart φ ≤ p.ε := by
  have hε1 := eps_lt_one p
  have hφm := phiStar_mem hε hε1
  have hφ0 : 0 ≤ phiStar p.ε := le_of_lt hφm.1
  have hφπ : phiStar p.ε ≤ Real.pi := le_of_lt hφm.2
  have h := (xChart_strictAntiOn.antitoneOn)
    ⟨hφ0, hφπ⟩ ⟨le_trans hφ0 hφ, hπ⟩ hφ
  rwa [xChart_phiStar hε.le hε1.le] at h

theorem zChart_eq_zPlus {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (h0 : 0 ≤ φ) (hφ : φ ≤ phiStar p.ε) :
    zChart p φ = zPlusChart p φ := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have hx := xChart_ge_eps_left hε h0 hφ
  simp only [zChart, zPlusChart, abs_of_nonneg (sub_nonneg.mpr hx)]

theorem zChart_eq_zMinus {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hφ : phiStar p.ε ≤ φ) (hπ : φ ≤ Real.pi) :
    zChart p φ = zMinusChart p φ := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have hx := xChart_le_eps_right hε hφ hπ
  simp only [zChart, zMinusChart]
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  ring

theorem zChart_reflect (p : RealNorm) (φ : ℝ) :
    zChart p (2 * Real.pi - φ) = zChart p φ := by
  simp only [zChart, xChart, Real.cos_two_pi_sub]

/-! ## Pointwise `Iover` integrands, including endpoints -/

theorem PhiA_over_what_zero (p : RealNorm) :
    PhiA 0 * (2 * what p.β₀ 0) =
      PhiA 0 / √(Pplus p.β₀ p.κ 0) + PhiA 0 / √(Pminus p.β₀ p.κ 0) := by
  have hP : TheoremZ.Pplus p.β₀ p.κ 0 = 1 := by simp [TheoremZ.Pplus]
  have hM : TheoremZ.Pminus p.β₀ p.κ 0 = 1 := by simp [TheoremZ.Pminus]
  have hw : what p.β₀ 0 = 1 := what_at_zero _
  rw [PhiA_zero, hw, hP, hM, Real.sqrt_one]
  norm_num

theorem PhiA_over_what_icc (p : RealNorm) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ (3 : ℝ) / 4) :
    PhiA z * (2 * what p.β₀ z) =
      PhiA z / √(Pplus p.β₀ p.κ z) + PhiA z / √(Pminus p.β₀ p.κ z) := by
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h]; exact PhiA_over_what_zero p
  · exact PhiA_over_what p h hz

theorem ibPlus_eq_Phi_over_closed (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz0 : 0 < z) (hz : z ≤ p.zPlus hε) :
    ibPlus p hε z = PhiB z / √(Pplus p.β₀ p.κ z) := by
  rcases eq_or_lt_of_le hz with h | h
  · have hP : Pplus p.β₀ p.κ z = 0 := by rw [h, Pplus_at_zPlus]
    have hgap : (p.zPlus hε - z) ^ (-((1 : ℝ) / 2)) = 0 := by
      rw [h, sub_self, Real.zero_rpow (by norm_num)]
    simp only [ibPlus, intgPlus, hgap, mul_zero]
    rw [hP, Real.sqrt_zero, div_zero]
  · exact ibPlus_eq_Phi_over p hε hz0 h

theorem ibMinus_eq_Phi_over_closed (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z ≤ p.zMinus) :
    ibMinus p z = PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z) := by
  rcases eq_or_lt_of_le hz with h | h
  · have hP : TheoremZ.Pminus p.β₀ p.κ z = 0 := by rw [h, Pminus_at_zMinus]
    have hgap : (p.zMinus - z) ^ (-((1 : ℝ) / 2)) = 0 := by
      rw [h, sub_self, Real.zero_rpow (by norm_num)]
    simp only [ibMinus, intgMinus, hgap, mul_zero]
    rw [hP, Real.sqrt_zero, div_zero]
  · exact ibMinus_eq_Phi_over p hz0 h

/-! ## Continuity / integrability of `Φ/√P_σ` -/

theorem continuousOn_invSqrtPplus (p : RealNorm) (hε : 0 < p.ε) :
    ContinuousOn (fun z => (√(Pplus p.β₀ p.κ z))⁻¹)
      (Icc (0 : ℝ) (3 / 4)) := by
  refine ContinuousOn.inv₀ ?_ ?_
  · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.sqrt
  · intro z hz
    refine ne_of_gt (Real.sqrt_pos.mpr ?_)
    exact Pplus_pos_lt_zPlus p hε hz.1
      (lt_of_le_of_lt hz.2 p.zPlus_gt_three_quarters)

theorem continuousOn_invSqrtPminus (p : RealNorm) :
    ContinuousOn (fun z => (√(TheoremZ.Pminus p.β₀ p.κ z))⁻¹)
      (Icc (0 : ℝ) (3 / 4)) := by
  refine ContinuousOn.inv₀ ?_ ?_
  · exact ((continuous_const.sub (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn.sqrt
  · intro z hz
    refine ne_of_gt (Real.sqrt_pos.mpr ?_)
    exact Pminus_pos_lt_zMinus p hz.1
      (lt_of_le_of_lt hz.2 p.zMinus_gt_three_quarters)

theorem intervalIntegrable_PhiA_overPlus (p : RealNorm) (hε : 0 < p.ε) :
    IntervalIntegrable (fun z => PhiA z / √(Pplus p.β₀ p.κ z))
      volume 0 ((3 : ℝ) / 4) := by
  have hf : ContinuousOn (fun z => (√(Pplus p.β₀ p.κ z))⁻¹)
      (uIcc (0 : ℝ) (3 / 4)) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact continuousOn_invSqrtPplus p hε
  simpa [div_eq_mul_inv] using intervalIntegrable_PhiA_mul hf

theorem intervalIntegrable_PhiA_overMinus (p : RealNorm) :
    IntervalIntegrable (fun z => PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z))
      volume 0 ((3 : ℝ) / 4) := by
  have hf : ContinuousOn (fun z => (√(TheoremZ.Pminus p.β₀ p.κ z))⁻¹)
      (uIcc (0 : ℝ) (3 / 4)) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact continuousOn_invSqrtPminus p
  simpa [div_eq_mul_inv] using intervalIntegrable_PhiA_mul hf

theorem IA_eq_over_sum (p : RealNorm) (hε : 0 < p.ε) :
    IA p =
      (∫ z in (0 : ℝ)..((3 : ℝ) / 4), PhiA z / √(Pplus p.β₀ p.κ z)) +
        ∫ z in (0 : ℝ)..((3 : ℝ) / 4),
          PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z) := by
  have hle : (0 : ℝ) ≤ (3 : ℝ) / 4 := by norm_num
  have hP := intervalIntegrable_PhiA_overPlus p hε
  have hM := intervalIntegrable_PhiA_overMinus p
  have hw := intervalIntegrable_PhiA_what p
  have h2w : IntervalIntegrable (fun z => PhiA z * (2 * what p.β₀ z))
      volume 0 ((3 : ℝ) / 4) := by
    have : (fun z : ℝ => PhiA z * (2 * what p.β₀ z)) =
        fun z => 2 * (PhiA z * what p.β₀ z) := by
      funext z; ring
    rw [this]
    exact hw.const_mul 2
  have hsum : IntervalIntegrable
      (fun z => PhiA z / √(Pplus p.β₀ p.κ z) +
        PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z))
      volume 0 ((3 : ℝ) / 4) := hP.add hM
  have hcong :
      (∫ z in (0 : ℝ)..((3 : ℝ) / 4), PhiA z * (2 * what p.β₀ z)) =
        ∫ z in (0 : ℝ)..((3 : ℝ) / 4),
          PhiA z / √(Pplus p.β₀ p.κ z) +
            PhiA z / √(TheoremZ.Pminus p.β₀ p.κ z) :=
    intervalIntegral.integral_congr fun z hz => by
      have hzI : z ∈ Icc (0 : ℝ) (3 / 4) := by
        rwa [uIcc_of_le hle] at hz
      exact PhiA_over_what_icc p hzI.1 hzI.2
  have hIA : IA p =
      ∫ z in (0 : ℝ)..((3 : ℝ) / 4), PhiA z * (2 * what p.β₀ z) := by
    simp only [IA]
    have hfun : (fun z : ℝ => PhiA z * (2 * what p.β₀ z)) =
        fun z => (2 : ℝ) * (PhiA z * what p.β₀ z) := by
      funext z; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hIA, hcong, intervalIntegral.integral_add hP hM]

theorem IBplus_eq_over (p : RealNorm) (hε : 0 < p.ε) :
    IBplus p hε =
      ∫ z in ((3 : ℝ) / 4)..(p.zPlus hε),
        PhiB z / √(Pplus p.β₀ p.κ z) := by
  have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
  refine intervalIntegral.integral_congr fun z hz => ?_
  have hzI : z ∈ Icc ((3 : ℝ) / 4) (p.zPlus hε) := by
    rwa [uIcc_of_le hle] at hz
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hzI.1
  exact ibPlus_eq_Phi_over_closed p hε hz0 hzI.2

theorem IBminus_eq_over (p : RealNorm) :
    IBminus p =
      ∫ z in ((3 : ℝ) / 4)..p.zMinus,
        PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z) := by
  have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
  refine intervalIntegral.integral_congr fun z hz => ?_
  have hzI : z ∈ Icc ((3 : ℝ) / 4) p.zMinus := by
    rwa [uIcc_of_le hle] at hz
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hzI.1
  exact ibMinus_eq_Phi_over_closed p hz0 hzI.2

theorem intervalIntegrable_PhiB_overPlus (p : RealNorm) (hε : 0 < p.ε) :
    IntervalIntegrable (fun z => PhiB z / √(Pplus p.β₀ p.κ z))
      volume ((3 : ℝ) / 4) (p.zPlus hε) := by
  have h := intervalIntegrable_ibPlus p hε
  refine h.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro z hz
  have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
  have hzI : z ∈ Ioc ((3 : ℝ) / 4) (p.zPlus hε) := by
    rwa [uIoc_of_le hle] at hz
  have hz0 : 0 < z := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hzI.1
  exact ibPlus_eq_Phi_over_closed p hε hz0 hzI.2

theorem intervalIntegrable_PhiB_overMinus (p : RealNorm) :
    IntervalIntegrable (fun z => PhiB z / √(TheoremZ.Pminus p.β₀ p.κ z))
      volume ((3 : ℝ) / 4) p.zMinus := by
  have h := intervalIntegrable_ibMinus p
  refine h.congr ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
  intro z hz
  have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
  have hzI : z ∈ Ioc ((3 : ℝ) / 4) p.zMinus := by
    rwa [uIoc_of_le hle] at hz
  have hz0 : 0 < z := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hzI.1
  exact ibMinus_eq_Phi_over_closed p hz0 hzI.2

end LeanEhpD3.CoareaJac
