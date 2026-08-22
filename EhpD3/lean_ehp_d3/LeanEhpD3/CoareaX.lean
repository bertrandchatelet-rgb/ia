import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaLemmaB
import LeanEhpD3.CoareaU
import LeanEhpD3.CoareaVieta
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Vieta of `xOf` and `SigmaHat = ∑ |xOf|`

Off the critical locus, `xOf = cbrt(27 Pi) / u` and the `u`-Vieta give
`sum xOf = 0` and `prod xOf = 1`. Combined with `SigmaHat_eq_sum_abs`.
-/

namespace LeanEhpD3.CoareaX

open Complex Polynomial
open LeanEhpD3.Coarea LeanEhpD3.CoareaCardano LeanEhpD3.CoareaFiber
open LeanEhpD3.CoareaLemmaA LeanEhpD3.CoareaLemmaB
open LeanEhpD3.CoareaU LeanEhpD3.CoareaVieta
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ

theorem xOf_eq_c_div_u (p : RealNorm) (φ : ℝ) (z : ℂ) :
    xOf p φ z = cbrtPi p φ / uOf p z :=
  rfl

theorem sum_xOf {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    xOf p φ z1 + xOf p φ z2 + xOf p φ z3 = 0 := by
  have hu1 := uOf_ne_zero_of_PiC (fiber_root1 hs) hPi
  have hu2 := uOf_ne_zero_of_PiC (fiber_root2 hs) hPi
  have hu3 := uOf_ne_zero_of_PiC (fiber_root3 hs) hPi
  have he2 := e2_uOf hs
  have hprod := prod_uOf hs
  have hc0 := cbrtPi_ne_zero hPi
  simp only [xOf_eq_c_div_u]
  -- ∑ c/u = c · e₂(u) / ∏u = 0
  have hsum :
      cbrtPi p φ / uOf p z1 + cbrtPi p φ / uOf p z2 + cbrtPi p φ / uOf p z3 =
        cbrtPi p φ * (uOf p z2 * uOf p z3 + uOf p z1 * uOf p z3 +
          uOf p z1 * uOf p z2) / (uOf p z1 * uOf p z2 * uOf p z3) := by
    field_simp [hu1, hu2, hu3]
    ring
  have he2' :
      uOf p z2 * uOf p z3 + uOf p z1 * uOf p z3 + uOf p z1 * uOf p z2 = 0 := by
    linear_combination he2
  rw [hsum, he2', hprod]
  simp

theorem prod_xOf {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    xOf p φ z1 * xOf p φ z2 * xOf p φ z3 = 1 := by
  have hu1 := uOf_ne_zero_of_PiC (fiber_root1 hs) hPi
  have hu2 := uOf_ne_zero_of_PiC (fiber_root2 hs) hPi
  have hu3 := uOf_ne_zero_of_PiC (fiber_root3 hs) hPi
  have hprod := prod_uOf hs
  have hc := cbrtPi_pow hPi
  simp only [xOf_eq_c_div_u, div_mul_div_comm, div_mul_div_comm]
  have : cbrtPi p φ * cbrtPi p φ * cbrtPi p φ / (uOf p z1 * uOf p z2 * uOf p z3) =
      cbrtPi p φ ^ 3 / (uOf p z1 * uOf p z2 * uOf p z3) := by ring
  rw [this, hc, hprod]
  have h27 : (27 : ℂ) ≠ 0 := by norm_num
  field_simp [h27, hPi]

/-- Off the critical locus, `SigmaHat` is the sum of the three `|xOf|`. -/
theorem SigmaHat_eq_triple {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    SigmaHat p φ =
      Complex.abs (xOf p φ z1) + Complex.abs (xOf p φ z2) +
        Complex.abs (xOf p φ z3) := by
  have h := SigmaHat_eq_sum_abs hPi
  have hmap :
      ((cardanoPoly p - C (lam φ)).roots.map
          fun z => Complex.abs (xOf p φ z)).sum =
        Complex.abs (xOf p φ z1) + Complex.abs (xOf p φ z2) +
          Complex.abs (xOf p φ z3) := by
    have hs' : (cardanoPoly p - C (lam φ)).roots = {z1, z2, z3} := by
      simpa [fiberPoly] using hs
    rw [hs']
    simp [add_assoc]
  rw [h, hmap]

end LeanEhpD3.CoareaX
