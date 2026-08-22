import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaLemmaB
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremC
import LeanEhpD3.TheoremZ

/-!
# Cardano data of a fibre — cubic for `xOf`

Normalized roots `x = cbrt(27 Π) / u` satisfy `x³ - 3γ x - 1 = 0`
with `γ = A / cbrt(27 Π)`, and `g = |γ|`.
-/

namespace LeanEhpD3.CoareaCardano

open Complex Polynomial
open LeanEhpD3.Coarea LeanEhpD3.CoareaLemmaA LeanEhpD3.CoareaLemmaB
open LeanEhpD3.CoareaFiber LeanEhpD3.Geometric LeanEhpD3.TheoremC
open LeanEhpD3.TheoremZ

/-- Cube root of the pencil, `c = (27 Π)^{1/3}`. -/
noncomputable def cbrtPi (p : RealNorm) (φ : ℝ) : ℂ :=
  cbrt (27 * PiC p φ)

/-- Cardano parameter `γ = A / c`. -/
noncomputable def gamma (p : RealNorm) (φ : ℝ) : ℂ :=
  Aℂ p / cbrtPi p φ

theorem cbrtPi_pow {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    cbrtPi p φ ^ 3 = 27 * PiC p φ := by
  have h27 : (27 : ℂ) ≠ 0 := by norm_num
  exact cbrt_pow_three (mul_ne_zero h27 hPi)

theorem cbrtPi_ne_zero {p : RealNorm} {φ : ℝ} (_hPi : PiC p φ ≠ 0) :
    cbrtPi p φ ≠ 0 :=
  cbrt_ne_zero

/-- Each normalized fibre root satisfies the depressed cubic. -/
theorem xOf_cubic {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hz : z ∈ (cardanoPoly p - C (lam φ)).roots)
    (hPi : PiC p φ ≠ 0) :
    xOf p φ z ^ 3 - 3 * gamma p φ * xOf p φ z - 1 = 0 := by
  have hu := uOf_ne_zero_of_PiC hz hPi
  have hid := u_cubic_eq_PiC hz
  have hc := cbrtPi_pow hPi
  have hc0 := cbrtPi_ne_zero hPi
  have hx : xOf p φ z = cbrtPi p φ / uOf p z := rfl
  have hx3 : xOf p φ z ^ 3 = (27 * PiC p φ) / uOf p z ^ 3 := by
    rw [hx, div_pow, hc]
  have : 1 + 3 * Aℂ p / uOf p z = xOf p φ z ^ 3 := by
    have hune : uOf p z ≠ 0 := hu
    have hquot :
        (uOf p z ^ 3 + 3 * Aℂ p * uOf p z ^ 2) / uOf p z ^ 3 =
          27 * PiC p φ / uOf p z ^ 3 := by
      rw [hid]
    have hL : (uOf p z ^ 3 + 3 * Aℂ p * uOf p z ^ 2) / uOf p z ^ 3 =
        1 + 3 * Aℂ p / uOf p z := by
      field_simp [hune]
      ring
    rw [← hx3] at hquot
    rwa [hL] at hquot
  have hx0 : xOf p φ z ≠ 0 := by
    rw [hx]
    exact div_ne_zero hc0 hu
  have hγ : 3 * Aℂ p / uOf p z = 3 * gamma p φ * xOf p φ z := by
    simp only [gamma, hx]
    field_simp [hu, hc0, hx0]
  rw [hγ] at this
  have hxeq : xOf p φ z ^ 3 = 1 + 3 * gamma p φ * xOf p φ z := this.symm
  rw [hxeq]
  ring

/-- Radial coordinate `g = |γ|`. -/
noncomputable def gOf (p : RealNorm) (φ : ℝ) : ℝ :=
  Complex.abs (gamma p φ)

theorem abs_cbrtPi {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    Complex.abs (cbrtPi p φ) = 3 * PiAbs p φ ^ ((1 : ℝ) / 3) := by
  have h27 : (27 : ℂ) ≠ 0 := by norm_num
  have harg : 27 * PiC p φ ≠ 0 := mul_ne_zero h27 hPi
  simp only [cbrtPi, abs_cbrt_of_ne_zero harg, map_mul]
  have h27a : Complex.abs (27 : ℂ) = 27 := by norm_num
  rw [h27a, abs_PiC, Real.mul_rpow (by norm_num) (PiAbs_nonneg p φ),
    twentyseven_rpow]

theorem gOf_eq {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    gOf p φ = cardanoA p / (3 * PiAbs p φ ^ ((1 : ℝ) / 3)) := by
  simp only [gOf, gamma, map_div₀, Aℂ, abs_cbrtPi hPi]
  have hA : Complex.abs (cardanoA p : ℂ) = cardanoA p := by
    have : 0 ≤ cardanoA p := by
      simp only [cardanoA]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg p.hκ _)
    exact Complex.abs_ofReal _ ▸ abs_of_nonneg this
  rw [hA]

theorem gOf_nonneg (p : RealNorm) (φ : ℝ) : 0 ≤ gOf p φ :=
  Complex.abs.nonneg _

/-- Cardano identity: `(ω^j P + ω^{-j} Q)³ = P³+Q³ + 3 PQ (ω^j P + ω^{-j} Q)`. -/
theorem xj_cube_id (P Q : ℂ) (j : ℕ) :
    xj P Q j ^ 3 =
      P ^ 3 + Q ^ 3 + 3 * (P * Q) * xj P Q j := by
  set a := omega ^ j * P
  set b := omega ^ (2 * j) * Q
  have hexp : (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * a * b * (a + b) := by ring
  have ha : a ^ 3 = P ^ 3 := by
    simp only [a]
    rw [mul_pow, ← pow_mul, mul_comm j, omega_pow_three_mul, one_mul]
  have hb : b ^ 3 = Q ^ 3 := by
    simp only [b]
    rw [mul_pow, ← pow_mul]
    have : 2 * j * 3 = 3 * (2 * j) := by ring
    rw [this, omega_pow_three_mul, one_mul]
  have hab : a * b = P * Q := by
    simp only [a, b]
    calc omega ^ j * P * (omega ^ (2 * j) * Q)
        = (omega ^ (2 * j) * omega ^ j) * (P * Q) := by ring
      _ = 1 * (P * Q) := by rw [omega_pow_add_two]
      _ = P * Q := one_mul _
  simp only [xj]
  change (a + b) ^ 3 = P ^ 3 + Q ^ 3 + 3 * (P * Q) * (a + b)
  rw [hexp, ha, hb]
  have hassoc : 3 * a * b = 3 * (a * b) := by ring
  rw [hassoc, hab]

theorem xj_cubic {P Q γ : ℂ} (j : ℕ)
    (hsum : P ^ 3 + Q ^ 3 = 1) (hprod : P * Q = γ) :
    xj P Q j ^ 3 - 3 * γ * xj P Q j - 1 = 0 := by
  have h := xj_cube_id P Q j
  rw [h, hsum, hprod]
  ring

end LeanEhpD3.CoareaCardano
