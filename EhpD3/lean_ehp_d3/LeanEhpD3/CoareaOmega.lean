import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaHead
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Radial coordinate `Ω = |Π|/κ²` and the majorants `N_A`, `N_B`

Paper (Parts IV–VII): `g = Ω^{-1/3}`, `N_A Ω^{-1/3} = Φ_A`, `N_B Ω^{-1/3} = Φ_B`.
-/

namespace LeanEhpD3.CoareaOmega

open Real
open LeanEhpD3.Coarea LeanEhpD3.CoareaCardano LeanEhpD3.CoareaFiber
open LeanEhpD3.CoareaHead LeanEhpD3.Geometric LeanEhpD3.TheoremZ

/-- Pencil ratio `Ω = |Π| / κ²`. -/
noncomputable def Omega (p : RealNorm) (φ : ℝ) : ℝ :=
  PiAbs p φ / p.κ ^ 2

/-- Zone-A Cardano majorant of `Σ` (Theorem M / V2). -/
noncomputable def NA (g : ℝ) : ℝ :=
  2 * √(3 * g) + 1 / (2 * g)

/-- Zone-B Cardano majorant of `Σ − 3` (Theorem D / V3). -/
noncomputable def NBdef (g : ℝ) : ℝ :=
  (3 : ℝ) / 4 * g ^ 2 + (7 : ℝ) / 4 * g ^ 3

/-- Piecewise radial majorant of `Σ − 3`. -/
noncomputable def Nof (g : ℝ) : ℝ :=
  if (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g then NA g - 3 else NBdef g

/-- Chart coordinate `z = 1/(4g³) = Ω/4`. -/
noncomputable def zOf (g : ℝ) : ℝ :=
  1 / (4 * g ^ 3)

theorem dint_eq_scale {p : RealNorm} {φ : ℝ} (hPi : 0 < PiAbs p φ) :
    dint p φ = ((SigmaHat p φ - 3) / 3) * gint p φ := by
  have hpow : PiAbs p φ ^ ((1 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hPi _)
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hneg : PiAbs p φ ^ (-((1 : ℝ) / 3)) =
      (PiAbs p φ ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (le_of_lt hPi) _
  simp only [dint, gint, SigmaHat, hneg]
  field_simp [hpow, h3]

theorem Omega_pos {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : 0 < PiAbs p φ) :
    0 < Omega p φ :=
  div_pos hPi (sq_pos_of_pos hpκ)

theorem Omega_eq_four_z {p : RealNorm} {φ : ℝ} :
    Omega p φ = 4 * |xChart φ - p.ε| / p.κ ^ 2 := by
  simp only [Omega, PiAbs_eq_four_x, xChart]

theorem gOf_eq_Omega {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : PiC p φ ≠ 0) :
    gOf p φ = Omega p φ ^ (-((1 : ℝ) / 3)) := by
  have hpos := PiAbs_pos_of_PiC hPi
  have hg := gOf_eq hPi
  have hκ0 : 0 ≤ p.κ := le_of_lt hpκ
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  have hκ23 : 0 < p.κ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hpκ _
  have hPi3 : 0 < PiAbs p φ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
  have hΩpos : 0 < Omega p φ := by
    simp only [Omega]
    exact div_pos hpos hκ2
  have hpow :
      (PiAbs p φ / p.κ ^ 2) ^ (-((1 : ℝ) / 3)) =
        p.κ ^ ((2 : ℝ) / 3) / PiAbs p φ ^ ((1 : ℝ) / 3) := by
    rw [Real.div_rpow (le_of_lt hpos) (le_of_lt hκ2)]
    have hsq : (p.κ ^ 2) ^ ((1 : ℝ) / 3) = p.κ ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0]
      norm_num
    rw [Real.rpow_neg (le_of_lt hpos), Real.rpow_neg (le_of_lt hκ2), hsq]
    field_simp [ne_of_gt hPi3, ne_of_gt hκ23]
  rw [hg, cardanoA, Omega, hpow]
  field_simp [h3, ne_of_gt hκ23, ne_of_gt hPi3]
  ring

theorem zOf_pos {g : ℝ} (hg : 0 < g) : 0 < zOf g :=
  div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos hg 3))

theorem zOf_inv {g : ℝ} (hg : 0 < g) : (zOf g)⁻¹ = 4 * g ^ 3 := by
  have hne : (4 : ℝ) * g ^ 3 ≠ 0 := ne_of_gt (mul_pos (by norm_num) (pow_pos hg 3))
  simp only [zOf]
  field_simp [hne]

theorem zOf_pow_neg_half {g : ℝ} (hg : 0 < g) :
    zOf g ^ (-((1 : ℝ) / 2)) = 2 * g ^ ((3 : ℝ) / 2) := by
  have hz := zOf_pos hg
  have hinv : zOf g ^ (-((1 : ℝ) / 2)) = (zOf g)⁻¹ ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_neg (le_of_lt hz), Real.inv_rpow (le_of_lt hz)]
  rw [hinv, zOf_inv hg, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (pow_nonneg (le_of_lt hg) 3)]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hg3 : (g ^ 3) ^ ((1 : ℝ) / 2) = g ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hg)]
    norm_num
  rw [h4, hg3]

theorem zOf_pow_neg_third {g : ℝ} (hg : 0 < g) :
    zOf g ^ (-((1 : ℝ) / 3)) = (4 : ℝ) ^ ((1 : ℝ) / 3) * g := by
  have hz := zOf_pos hg
  have hinv : zOf g ^ (-((1 : ℝ) / 3)) = (zOf g)⁻¹ ^ ((1 : ℝ) / 3) := by
    rw [Real.rpow_neg (le_of_lt hz), Real.inv_rpow (le_of_lt hz)]
  rw [hinv, zOf_inv hg, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (pow_nonneg (le_of_lt hg) 3)]
  have hg3 : (g ^ 3) ^ ((1 : ℝ) / 3) = g := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hg)]
    norm_num
  rw [hg3]

theorem zOf_pow_neg_four_thirds {g : ℝ} (hg : 0 < g) :
    zOf g ^ (-((4 : ℝ) / 3)) = (4 : ℝ) ^ ((4 : ℝ) / 3) * g ^ (4 : ℝ) := by
  have hz := zOf_pos hg
  have hinv : zOf g ^ (-((4 : ℝ) / 3)) = (zOf g)⁻¹ ^ ((4 : ℝ) / 3) := by
    rw [Real.rpow_neg (le_of_lt hz), Real.inv_rpow (le_of_lt hz)]
  rw [hinv, zOf_inv hg, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
    (pow_nonneg (le_of_lt hg) 3)]
  have hg3 : (g ^ 3) ^ ((4 : ℝ) / 3) = g ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast g 3, ← Real.rpow_mul (le_of_lt hg)]
    norm_num
  rw [hg3]

theorem sqrt_three_g_mul {g : ℝ} (hg : 0 < g) :
    √(3 * g) * g = √3 * g ^ ((3 : ℝ) / 2) := by
  have hmul : √(3 * g) = √3 * √g :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) g
  have hpow : √g * g = g ^ ((3 : ℝ) / 2) := by
    have hsq : (√g * g) ^ 2 = (g ^ ((3 : ℝ) / 2)) ^ 2 := by
      have hL : (√g * g) ^ 2 = g ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hg)]
        ring
      have hR : (g ^ ((3 : ℝ) / 2)) ^ 2 = g ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hg)]
        norm_num
        exact Real.rpow_natCast g 3
      rw [hL, hR]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [hmul]
  calc
    √3 * √g * g = √3 * (√g * g) := by ring
    _ = √3 * g ^ ((3 : ℝ) / 2) := by rw [hpow]

/-- `(N_A − 3) · g = Φ_A(z)` with `z = 1/(4g³)`. -/
theorem NA_to_PhiA {g : ℝ} (hg : 0 < g) :
    (NA g - 3) * g = PhiA (zOf g) := by
  have hL :
      (2 * √(3 * g) + 1 / (2 * g) - 3) * g =
        2 * √(3 * g) * g + 1 / 2 - 3 * g := by
    field_simp [ne_of_gt hg]
    ring
  have h2 : 2 * √(3 * g) * g = √3 * (2 * g ^ ((3 : ℝ) / 2)) := by
    have := sqrt_three_g_mul hg
    linarith
  simp only [NA, PhiA]
  rw [hL, h2, ← zOf_pow_neg_half hg]
  have h3g : 3 * g = 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * zOf g ^ (-((1 : ℝ) / 3)) := by
    rw [zOf_pow_neg_third hg]
    have : (4 : ℝ) ^ (-((1 : ℝ) / 3)) * (4 : ℝ) ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      norm_num
    calc
      3 * g = 3 * 1 * g := by ring
      _ = 3 * ((4 : ℝ) ^ (-((1 : ℝ) / 3)) * (4 : ℝ) ^ ((1 : ℝ) / 3)) * g := by
            rw [this]
      _ = 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * ((4 : ℝ) ^ ((1 : ℝ) / 3) * g) := by ring
  linarith [h3g]

/-- `N_B · g = Φ_B(z)` with `z = 1/(4g³)`. -/
theorem NB_to_PhiB {g : ℝ} (hg : 0 < g) :
    NBdef g * g = PhiB (zOf g) := by
  have hL : NBdef g * g = (3 : ℝ) / 4 * g ^ 3 + (7 : ℝ) / 4 * g ^ 4 := by
    simp only [NBdef]; ring
  have hR1 : (3 : ℝ) / 16 * (zOf g)⁻¹ = (3 : ℝ) / 4 * g ^ 3 := by
    rw [zOf_inv hg]
    ring
  have hR2 :
      (7 / (4 : ℝ) ^ ((7 : ℝ) / 3)) * zOf g ^ (-((4 : ℝ) / 3)) =
        (7 : ℝ) / 4 * g ^ 4 := by
    have hz4 := zOf_pow_neg_four_thirds hg
    rw [hz4, ← Real.rpow_natCast]
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hpow : (4 : ℝ) ^ ((7 : ℝ) / 3) = (4 : ℝ) ^ ((4 : ℝ) / 3) * 4 := by
      have : (7 : ℝ) / 3 = (4 : ℝ) / 3 + 1 := by ring
      rw [this, Real.rpow_add h4, Real.rpow_one]
    rw [hpow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos h4 _)]
    ring
  simp only [PhiB]
  rw [hL, ← hR1, ← hR2]

theorem gint_eq_Omega_scale {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : 0 < PiAbs p φ) :
    gint p φ = p.κ ^ (-((2 : ℝ) / 3)) * Omega p φ ^ (-((1 : ℝ) / 3)) := by
  have hκ2 : 0 < p.κ ^ 2 := sq_pos_of_pos hpκ
  have hκ0 : 0 ≤ p.κ := le_of_lt hpκ
  simp only [gint, Omega]
  have hdiv : (PiAbs p φ / p.κ ^ 2) ^ (-((1 : ℝ) / 3)) =
      PiAbs p φ ^ (-((1 : ℝ) / 3)) * (p.κ ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [Real.div_rpow (le_of_lt hPi) (le_of_lt hκ2), Real.rpow_neg (le_of_lt hPi),
      Real.rpow_neg (le_of_lt hκ2)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hPi _),
      ne_of_gt (Real.rpow_pos_of_pos hκ2 _)]
  have hsq : (p.κ ^ 2) ^ ((1 : ℝ) / 3) = p.κ ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0]
    norm_num
  have hinv : p.κ ^ (-((2 : ℝ) / 3)) * p.κ ^ ((2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hpκ]
    norm_num
  calc
    PiAbs p φ ^ (-((1 : ℝ) / 3))
        = 1 * PiAbs p φ ^ (-((1 : ℝ) / 3)) := (one_mul _).symm
    _ = (p.κ ^ (-((2 : ℝ) / 3)) * p.κ ^ ((2 : ℝ) / 3)) *
          PiAbs p φ ^ (-((1 : ℝ) / 3)) := by rw [hinv]
    _ = p.κ ^ (-((2 : ℝ) / 3)) *
          (PiAbs p φ ^ (-((1 : ℝ) / 3)) * p.κ ^ ((2 : ℝ) / 3)) := by ring
    _ = p.κ ^ (-((2 : ℝ) / 3)) *
          (PiAbs p φ / p.κ ^ 2) ^ (-((1 : ℝ) / 3)) := by
        rw [hdiv, hsq]

end LeanEhpD3.CoareaOmega
