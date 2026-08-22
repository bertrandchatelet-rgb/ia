import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaLemmaB
import LeanEhpD3.CoareaPQ
import LeanEhpD3.CoareaU
import LeanEhpD3.CoareaVieta
import LeanEhpD3.CoareaX
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremC
import LeanEhpD3.TheoremZ

/-!
# Multiset identification `{xOf} = {xⱼ}` as roots of `X³ − 3γ X − 1`
-/

namespace LeanEhpD3.CoareaRoots

open Complex Polynomial
open LeanEhpD3.Coarea LeanEhpD3.CoareaCardano
open LeanEhpD3.CoareaLemmaA LeanEhpD3.CoareaLemmaB
open LeanEhpD3.CoareaPQ LeanEhpD3.CoareaU
open LeanEhpD3.CoareaVieta LeanEhpD3.CoareaX
open LeanEhpD3.Geometric LeanEhpD3.TheoremC LeanEhpD3.TheoremZ

/-- Second elementary symmetric function of the three `xOf`. -/
theorem e2_xOf {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    xOf p φ z1 * xOf p φ z2 + xOf p φ z1 * xOf p φ z3 +
        xOf p φ z2 * xOf p φ z3 =
      -3 * gamma p φ := by
  have hu1 := uOf_ne_zero_of_PiC (fiber_root1 hs) hPi
  have hu2 := uOf_ne_zero_of_PiC (fiber_root2 hs) hPi
  have hu3 := uOf_ne_zero_of_PiC (fiber_root3 hs) hPi
  have hsumu := sum_uOf hs
  have hprodu := prod_uOf hs
  have hc0 := cbrtPi_ne_zero hPi
  have hc := cbrtPi_pow hPi
  simp only [xOf_eq_c_div_u, gamma]
  -- e₂(c/u) = c² (∑ u) / ∏ u
  have hexp :
      (cbrtPi p φ / uOf p z1) * (cbrtPi p φ / uOf p z2) +
          (cbrtPi p φ / uOf p z1) * (cbrtPi p φ / uOf p z3) +
          (cbrtPi p φ / uOf p z2) * (cbrtPi p φ / uOf p z3) =
        cbrtPi p φ ^ 2 * (uOf p z1 + uOf p z2 + uOf p z3) /
          (uOf p z1 * uOf p z2 * uOf p z3) := by
    field_simp [hu1, hu2, hu3]
    ring
  rw [hexp, hsumu, hprodu]
  have h27 : (27 : ℂ) ≠ 0 := by norm_num
  have hquot :
      cbrtPi p φ ^ 2 * (-3 * Aℂ p) / (27 * PiC p φ) =
        -3 * (Aℂ p / cbrtPi p φ) := by
    have hc3 : 27 * PiC p φ = cbrtPi p φ ^ 3 := hc.symm
    rw [hc3]
    field_simp [hc0]
    ring
  exact hquot

/-- Vieta expansion of `(X-x)(X-y)(X-z)`. -/
theorem prod_X_sub_C_triple (x y z : ℂ) :
    (X - C x) * (X - C y) * (X - C z) =
      X ^ 3 - C (x + y + z) * X ^ 2 + C (x * y + x * z + y * z) * X
        - C (x * y * z) := by
  simp only [sub_eq_add_neg, C_add, C_mul, C_neg]
  ring

theorem cubic_of_vieta {x y z γ : ℂ}
    (hsum : x + y + z = 0)
    (he2 : x * y + x * z + y * z = -3 * γ)
    (hprod : x * y * z = 1) :
    (X - C x) * (X - C y) * (X - C z) = X ^ 3 - C (3 * γ) * X - 1 := by
  rw [prod_X_sub_C_triple, hsum, he2, hprod]
  simp [C_0, C_neg]
  ring

theorem roots_triple (x y z : ℂ) :
    ((X - C x) * (X - C y) * (X - C z) : ℂ[X]).roots = {x, y, z} := by
  have h := roots_multiset_prod_X_sub_C ({x, y, z} : Multiset ℂ)
  have hmap :
      (({x, y, z} : Multiset ℂ).map fun a => X - C a).prod =
        (X - C x) * (X - C y) * (X - C z) := by
    simp [mul_assoc]
  rwa [← hmap]

theorem xOf_roots_eq_xCubic {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    ({xOf p φ z1, xOf p φ z2, xOf p φ z3} : Multiset ℂ) =
      (xCubic p φ).roots := by
  have hsum := sum_xOf hs hPi
  have he2 := e2_xOf hs hPi
  have hprod := prod_xOf hs hPi
  have hpoly := cubic_of_vieta hsum he2 hprod
  have hroots := roots_triple (xOf p φ z1) (xOf p φ z2) (xOf p φ z3)
  have hxC : xCubic p φ = X ^ 3 - C (3 * gamma p φ) * X - 1 := rfl
  rw [hxC, ← hpoly, hroots]

theorem e2_xj_gamma (γ : ℂ) :
    xj (Pof γ) (Qof γ) 0 * xj (Pof γ) (Qof γ) 1 +
        xj (Pof γ) (Qof γ) 0 * xj (Pof γ) (Qof γ) 2 +
        xj (Pof γ) (Qof γ) 1 * xj (Pof γ) (Qof γ) 2 =
      -3 * γ := by
  have h := e2_xj (Pof γ) (Qof γ)
  have hPQ : Pof γ * Qof γ = γ := Pof_mul_Qof γ (Pof_ne_zero γ)
  rw [h]
  have : -3 * Pof γ * Qof γ = -3 * (Pof γ * Qof γ) := by ring
  rw [this, hPQ]

theorem prod_xj_one (γ : ℂ) :
    xj (Pof γ) (Qof γ) 0 * xj (Pof γ) (Qof γ) 1 * xj (Pof γ) (Qof γ) 2 = 1 := by
  rw [prod_xj, Pof_add_Qof_cubes_all]

theorem xj_roots_eq_cubic (γ : ℂ) :
    ({xj (Pof γ) (Qof γ) 0, xj (Pof γ) (Qof γ) 1,
        xj (Pof γ) (Qof γ) 2} : Multiset ℂ) =
      (X ^ 3 - C (3 * γ) * X - 1 : ℂ[X]).roots := by
  have hsum := sum_xj (Pof γ) (Qof γ)
  have he2 := e2_xj_gamma γ
  have hprod := prod_xj_one γ
  have hpoly := cubic_of_vieta hsum he2 hprod
  have hroots := roots_triple (xj (Pof γ) (Qof γ) 0)
    (xj (Pof γ) (Qof γ) 1) (xj (Pof γ) (Qof γ) 2)
  rw [← hroots, hpoly]

theorem xj_roots_eq_xCubic (p : RealNorm) (φ : ℝ) :
    ({xj (Pof (gamma p φ)) (Qof (gamma p φ)) 0,
        xj (Pof (gamma p φ)) (Qof (gamma p φ)) 1,
        xj (Pof (gamma p φ)) (Qof (gamma p φ)) 2} : Multiset ℂ) =
      (xCubic p φ).roots := by
  simpa [xCubic] using xj_roots_eq_cubic (gamma p φ)

theorem xOf_eq_xj_multiset {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    ({xOf p φ z1, xOf p φ z2, xOf p φ z3} : Multiset ℂ) =
      {xj (Pof (gamma p φ)) (Qof (gamma p φ)) 0,
        xj (Pof (gamma p φ)) (Qof (gamma p φ)) 1,
        xj (Pof (gamma p φ)) (Qof (gamma p φ)) 2} := by
  rw [xOf_roots_eq_xCubic hs hPi, xj_roots_eq_xCubic]

theorem SigmaHat_eq_sum_xj {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3})
    (hPi : PiC p φ ≠ 0) :
    SigmaHat p φ =
      Complex.abs (xj (Pof (gamma p φ)) (Qof (gamma p φ)) 0) +
        Complex.abs (xj (Pof (gamma p φ)) (Qof (gamma p φ)) 1) +
        Complex.abs (xj (Pof (gamma p φ)) (Qof (gamma p φ)) 2) := by
  have h1 := SigmaHat_eq_triple hs hPi
  have hms := xOf_eq_xj_multiset hs hPi
  have hmap :
      (({xOf p φ z1, xOf p φ z2, xOf p φ z3} : Multiset ℂ).map Complex.abs).sum =
        (({xj (Pof (gamma p φ)) (Qof (gamma p φ)) 0,
            xj (Pof (gamma p φ)) (Qof (gamma p φ)) 1,
            xj (Pof (gamma p φ)) (Qof (gamma p φ)) 2} : Multiset ℂ).map
          Complex.abs).sum := by
    rw [hms]
  have hx :
      (({xOf p φ z1, xOf p φ z2, xOf p φ z3} : Multiset ℂ).map Complex.abs).sum =
        Complex.abs (xOf p φ z1) + Complex.abs (xOf p φ z2) +
          Complex.abs (xOf p φ z3) := by
    simp [add_assoc]
  have hy :
      (({xj (Pof (gamma p φ)) (Qof (gamma p φ)) 0,
            xj (Pof (gamma p φ)) (Qof (gamma p φ)) 1,
            xj (Pof (gamma p φ)) (Qof (gamma p φ)) 2} : Multiset ℂ).map
          Complex.abs).sum =
        Complex.abs (xj (Pof (gamma p φ)) (Qof (gamma p φ)) 0) +
          Complex.abs (xj (Pof (gamma p φ)) (Qof (gamma p φ)) 1) +
          Complex.abs (xj (Pof (gamma p φ)) (Qof (gamma p φ)) 2) := by
    simp [add_assoc]
  rw [h1, ← hx, hmap, hy]

end LeanEhpD3.CoareaRoots

