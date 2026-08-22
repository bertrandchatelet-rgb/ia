import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaVieta
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Fibre Vieta for `uOf`

`sum u = -3 A` from the cubic Vieta of the fibre.
-/

namespace LeanEhpD3.CoareaU

open Complex
open LeanEhpD3.Coarea
open LeanEhpD3.CoareaLemmaA
open LeanEhpD3.CoareaVieta
open LeanEhpD3.Geometric
open LeanEhpD3.TheoremZ

theorem esymm_zero (s : Multiset ℂ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_one (s : Multiset ℂ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map,
    Multiset.prod_singleton]

theorem esymm_cons_succ (n : ℕ) (a : ℂ) (s : Multiset ℂ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  have hcongr :
      (s.powersetCard n).map (fun t => (a ::ₘ t).prod) =
        (s.powersetCard n).map (fun t => a * t.prod) :=
    Multiset.map_congr rfl fun t _ => Multiset.prod_cons a t
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Function.comp_def, hcongr,
    Multiset.sum_map_mul_left]

theorem esymm2_pair (y z : ℂ) : (y ::ₘ {z}).esymm 2 = y * z := by
  have hz1 : ({z} : Multiset ℂ).esymm 1 = z := by simp [esymm_one]
  have hz2 : ({z} : Multiset ℂ).esymm 2 = 0 := by
    have hcard := Multiset.card_powersetCard 2 ({z} : Multiset ℂ)
    have hempty : ({z} : Multiset ℂ).powersetCard 2 = 0 :=
      Multiset.card_eq_zero.mp (by simp [hcard])
    simp [Multiset.esymm, hempty]
  rw [show (2 : ℕ) = 1 + 1 by norm_num, esymm_cons_succ, hz2, hz1]
  ring

theorem esymm2_triple (x y z : ℂ) :
    ({x, y, z} : Multiset ℂ).esymm 2 = x * y + x * z + y * z := by
  have hy1 : (y ::ₘ {z}).esymm 1 = y + z := by simp [esymm_one]
  have hform : ({x, y, z} : Multiset ℂ) = x ::ₘ y ::ₘ {z} := rfl
  rw [hform, show (2 : ℕ) = 1 + 1 by norm_num, esymm_cons_succ, esymm2_pair, hy1]
  ring

theorem sum_sq_of_sum_zero {z1 z2 z3 A : ℂ}
    (hsum : z1 + z2 + z3 = 0)
    (he2 : z1 * z2 + z1 * z3 + z2 * z3 = A) :
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = -2 * A := by
  have hexp : (z1 + z2 + z3) ^ 2 =
      z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + 2 * (z1 * z2 + z1 * z3 + z2 * z3) := by ring
  rw [hsum, he2] at hexp
  have h0 : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + 2 * A = 0 := by
    have : (0 : ℂ) ^ 2 = 0 := by ring
    rw [this] at hexp
    exact hexp.symm
  calc
    z1 ^ 2 + z2 ^ 2 + z3 ^ 2
        = z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + 2 * A - 2 * A := by ring
    _ = 0 - 2 * A := by rw [h0]
    _ = -2 * A := by ring

theorem fiber_triple_sum {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z1 + z2 + z3 = 0 := by
  have h := fiber_sum p φ
  have hsum : ({z1, z2, z3} : Multiset ℂ).sum = z1 + z2 + z3 := by
    simp [add_assoc]
  rw [hs, hsum] at h
  exact h

theorem fiber_triple_e2 {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z1 * z2 + z1 * z3 + z2 * z3 = Aℂ p := by
  have h := fiber_esymm2 p φ
  rw [hs, esymm2_triple] at h
  exact h

theorem fiber_triple_prod {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z1 * z2 * z3 = mu p φ := by
  have h := fiber_prod p φ
  have hprod : ({z1, z2, z3} : Multiset ℂ).prod = z1 * z2 * z3 := by
    simp [mul_assoc]
  rw [hs, hprod] at h
  exact h

theorem sum_uOf {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    uOf p z1 + uOf p z2 + uOf p z3 = -3 * Aℂ p := by
  have hsum := fiber_triple_sum hs
  have he2 := fiber_triple_e2 hs
  have hp2 := sum_sq_of_sum_zero hsum he2
  unfold uOf
  set A := Aℂ p
  have hexp :
      (3 * z1 ^ 2 + A) + (3 * z2 ^ 2 + A) + (3 * z3 ^ 2 + A) =
        3 * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) + 3 * A := by ring
  rw [hexp, hp2]
  ring

theorem fiber_root1 {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z1 ∈ (cardanoPoly p - Polynomial.C (lam φ)).roots := by
  have : z1 ∈ ({z1, z2, z3} : Multiset ℂ) := by simp
  rw [← hs] at this
  simpa [fiberPoly] using this

theorem fiber_root2 {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z2 ∈ (cardanoPoly p - Polynomial.C (lam φ)).roots := by
  have : z2 ∈ ({z1, z2, z3} : Multiset ℂ) := by simp
  rw [← hs] at this
  simpa [fiberPoly] using this

theorem fiber_root3 {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z3 ∈ (cardanoPoly p - Polynomial.C (lam φ)).roots := by
  have : z3 ∈ ({z1, z2, z3} : Multiset ℂ) := by simp
  rw [← hs] at this
  simpa [fiberPoly] using this

theorem power4_triple {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    z1 ^ 4 + z2 ^ 4 + z3 ^ 4 = 2 * Aℂ p ^ 2 := by
  have hsum := fiber_triple_sum hs
  have he2 := fiber_triple_e2 hs
  have hp2 := sum_sq_of_sum_zero hsum he2
  have hz1 : z1 ^ 3 = mu p φ - Aℂ p * z1 := by
    linear_combination fibre_eq (fiber_root1 hs)
  have hz2 : z2 ^ 3 = mu p φ - Aℂ p * z2 := by
    linear_combination fibre_eq (fiber_root2 hs)
  have hz3 : z3 ^ 3 = mu p φ - Aℂ p * z3 := by
    linear_combination fibre_eq (fiber_root3 hs)
  have hexp :
      z1 ^ 4 + z2 ^ 4 + z3 ^ 4 =
        mu p φ * (z1 + z2 + z3) - Aℂ p * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by
    calc
      z1 ^ 4 + z2 ^ 4 + z3 ^ 4
          = z1 * z1 ^ 3 + z2 * z2 ^ 3 + z3 * z3 ^ 3 := by ring
      _ = z1 * (mu p φ - Aℂ p * z1) + z2 * (mu p φ - Aℂ p * z2)
            + z3 * (mu p φ - Aℂ p * z3) := by rw [hz1, hz2, hz3]
      _ = mu p φ * (z1 + z2 + z3) - Aℂ p * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by ring
  rw [hexp, hsum, hp2]
  ring

theorem sum_uOf_sq {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    uOf p z1 ^ 2 + uOf p z2 ^ 2 + uOf p z3 ^ 2 = 9 * Aℂ p ^ 2 := by
  have hp2 := sum_sq_of_sum_zero (fiber_triple_sum hs) (fiber_triple_e2 hs)
  have hp4 := power4_triple hs
  unfold uOf
  set A := Aℂ p
  have hexp :
      (3 * z1 ^ 2 + A) ^ 2 + (3 * z2 ^ 2 + A) ^ 2 + (3 * z3 ^ 2 + A) ^ 2 =
        9 * (z1 ^ 4 + z2 ^ 4 + z3 ^ 4) + 6 * A * (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) +
          3 * A ^ 2 := by ring
  rw [hexp, hp4, hp2]
  ring

theorem e2_uOf {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    uOf p z1 * uOf p z2 + uOf p z1 * uOf p z3 + uOf p z2 * uOf p z3 = 0 := by
  have hsum := sum_uOf hs
  have hsq := sum_uOf_sq hs
  have hexp :
      (uOf p z1 + uOf p z2 + uOf p z3) ^ 2 =
        uOf p z1 ^ 2 + uOf p z2 ^ 2 + uOf p z3 ^ 2 +
          2 * (uOf p z1 * uOf p z2 + uOf p z1 * uOf p z3 +
            uOf p z2 * uOf p z3) := by ring
  rw [hsum, hsq] at hexp
  have h9 : (-3 * Aℂ p) ^ 2 = 9 * Aℂ p ^ 2 := by ring
  rw [h9] at hexp
  have h2 :
      2 * (uOf p z1 * uOf p z2 + uOf p z1 * uOf p z3 +
        uOf p z2 * uOf p z3) = 0 :=
    add_right_eq_self.mp hexp.symm
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h2).resolve_left h2ne

/-- Each `u` satisfies `u³ + 3A u² = 27 Π`, and the elementary
symmetric data force `∏ u = 27 Π`. -/
theorem prod_uOf {p : RealNorm} {φ : ℝ} {z1 z2 z3 : ℂ}
    (hs : (fiberPoly p φ).roots = {z1, z2, z3}) :
    uOf p z1 * uOf p z2 * uOf p z3 = 27 * PiC p φ := by
  have hsum := sum_uOf hs
  have he2 := e2_uOf hs
  have hid := u_cubic_eq_PiC (fiber_root1 hs)
  have hVieta :
      uOf p z1 ^ 3 - (uOf p z1 + uOf p z2 + uOf p z3) * uOf p z1 ^ 2 +
          (uOf p z1 * uOf p z2 + uOf p z1 * uOf p z3 +
            uOf p z2 * uOf p z3) * uOf p z1 -
        uOf p z1 * uOf p z2 * uOf p z3 = 0 := by ring
  rw [hsum, he2] at hVieta
  have hsimp :
      uOf p z1 ^ 3 + 3 * Aℂ p * uOf p z1 ^ 2 -
        uOf p z1 * uOf p z2 * uOf p z3 = 0 := by
    linear_combination hVieta
  linear_combination hid - hsimp

end LeanEhpD3.CoareaU
