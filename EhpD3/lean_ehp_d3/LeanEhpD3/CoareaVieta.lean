import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaLemmaB
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Fibre Vieta — `z³ + A z − μ` and the three `xOf`
-/

namespace LeanEhpD3.CoareaVieta

open Complex Polynomial
open LeanEhpD3.Coarea LeanEhpD3.CoareaCardano LeanEhpD3.CoareaFiber
open LeanEhpD3.CoareaLemmaA LeanEhpD3.CoareaLemmaB
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ

/-- Fibre polynomial `z³ + A z − μ`. -/
noncomputable def fiberPoly (p : RealNorm) (φ : ℝ) : ℂ[X] :=
  cardanoPoly p - C (lam φ)

theorem fiberPoly_eq (p : RealNorm) (φ : ℝ) :
    fiberPoly p φ = X ^ 3 + C (Aℂ p) * X - C (mu p φ) := by
  refine Polynomial.funext fun z => ?_
  simp only [fiberPoly, cardanoPoly, Aℂ, mu, eval_sub, eval_add, eval_pow, eval_X,
    eval_mul, eval_C]
  have hβ : ((-p.β₀ : ℝ) : ℂ) = -(p.β₀ : ℂ) := ofReal_neg _
  rw [hβ]
  ring

theorem fiberPoly_eq_add (p : RealNorm) (φ : ℝ) :
    fiberPoly p φ = X ^ 3 + (C (Aℂ p) * X - C (mu p φ)) := by
  rw [fiberPoly_eq]; ring

theorem fiber_tail_natDegree (p : RealNorm) (φ : ℝ) :
    (C (Aℂ p) * X - C (mu p φ)).natDegree ≤ 1 := by
  have h1 : (C (Aℂ p) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h0 : (C (mu p φ)).natDegree = 0 := natDegree_C _
  exact (natDegree_sub_le _ _).trans (sup_le h1 (h0.trans_le (by norm_num)))

theorem fiber_tail_degree_lt (p : RealNorm) (φ : ℝ) :
    degree (C (Aℂ p) * X - C (mu p φ)) < 3 := by
  have hle := fiber_tail_natDegree p φ
  have hdeg : degree (C (Aℂ p) * X - C (mu p φ)) ≤ 1 :=
    degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hle)
  exact lt_of_le_of_lt hdeg (by simp)

theorem fiberPoly_monic (p : RealNorm) (φ : ℝ) : (fiberPoly p φ).Monic := by
  rw [fiberPoly_eq_add]
  exact monic_X_pow_add (fiber_tail_degree_lt p φ)

theorem fiberPoly_natDegree (p : RealNorm) (φ : ℝ) :
    (fiberPoly p φ).natDegree = 3 := by
  have hdeg : degree (fiberPoly p φ) = 3 := by
    have hlt : degree (C (Aℂ p) * X - C (mu p φ)) < degree ((X : ℂ[X]) ^ 3) := by
      rw [degree_X_pow]
      exact fiber_tail_degree_lt p φ
    rw [fiberPoly_eq_add, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  exact natDegree_eq_of_degree_eq_some hdeg

theorem fiberPoly_splits (p : RealNorm) (φ : ℝ) :
    Splits (RingHom.id ℂ) (fiberPoly p φ) :=
  IsAlgClosed.splits _

theorem fiber_card (p : RealNorm) (φ : ℝ) :
    Multiset.card (fiberPoly p φ).roots = 3 := by
  have hmap := natDegree_eq_card_roots' (fiberPoly_splits p φ)
  simpa [Polynomial.map_id, fiberPoly_natDegree p φ] using hmap.symm

theorem fiber_nextCoeff (p : RealNorm) (φ : ℝ) :
    (fiberPoly p φ).nextCoeff = 0 := by
  have hpos : 0 < (fiberPoly p φ).natDegree := by
    rw [fiberPoly_natDegree]; norm_num
  rw [nextCoeff_of_natDegree_pos hpos, fiberPoly_natDegree, fiberPoly_eq]
  simp [coeff_X_pow, coeff_C, coeff_C_mul]

theorem fiber_sum (p : RealNorm) (φ : ℝ) :
    (fiberPoly p φ).roots.sum = 0 := by
  have h :=
    sum_roots_eq_nextCoeff_of_monic_of_split (fiberPoly_monic p φ)
      (fiberPoly_splits p φ)
  rw [fiber_nextCoeff] at h
  exact neg_eq_zero.mp h.symm

theorem fiber_coeff1 (p : RealNorm) (φ : ℝ) : (fiberPoly p φ).coeff 1 = Aℂ p := by
  rw [fiberPoly_eq]
  simp [coeff_X_pow, coeff_C, coeff_C_mul]

theorem fiber_esymm2 (p : RealNorm) (φ : ℝ) :
    (fiberPoly p φ).roots.esymm 2 = Aℂ p := by
  have hdeg := fiberPoly_natDegree p φ
  have hlead : (fiberPoly p φ).leadingCoeff = 1 := (fiberPoly_monic p φ)
  have hpow : (fiberPoly p φ).natDegree - 1 = 2 := hdeg.symm ▸ rfl
  have h' :
      (fiberPoly p φ).coeff 1 =
        (fiberPoly p φ).leadingCoeff * (-1) ^ ((fiberPoly p φ).natDegree - 1) *
          (fiberPoly p φ).roots.esymm ((fiberPoly p φ).natDegree - 1) :=
    coeff_eq_esymm_roots_of_splits (fiberPoly_splits p φ)
      (hdeg.symm ▸ (by norm_num : (1 : ℕ) ≤ 3))
  have hone : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [fiber_coeff1, hlead, hpow, hone, one_mul, one_mul] at h'
  exact h'.symm

theorem fiber_coeff0 (p : RealNorm) (φ : ℝ) : (fiberPoly p φ).coeff 0 = -mu p φ := by
  rw [fiberPoly_eq]
  simp [coeff_X_pow, coeff_C, coeff_C_mul]

theorem fiber_prod (p : RealNorm) (φ : ℝ) :
    (fiberPoly p φ).roots.prod = mu p φ := by
  have h :=
    prod_roots_eq_coeff_zero_of_monic_of_splits (fiberPoly_monic p φ)
      (fiberPoly_splits p φ)
  rw [fiber_coeff0, fiberPoly_natDegree] at h
  simp only [pow_succ, pow_zero, mul_one, neg_mul, one_mul] at h
  linear_combination h

theorem fiber_roots_triple (p : RealNorm) (φ : ℝ) :
    ∃ z1 z2 z3, (fiberPoly p φ).roots = {z1, z2, z3} :=
  Multiset.card_eq_three.mp (fiber_card p φ)

theorem fiberPoly_roots_eq (p : RealNorm) (φ : ℝ) :
    (fiberPoly p φ).roots = (cardanoPoly p - C (lam φ)).roots :=
  rfl

/-- Depressed cubic `X³ − 3γ X − 1`. -/
noncomputable def xCubic (p : RealNorm) (φ : ℝ) : ℂ[X] :=
  X ^ 3 - C (3 * gamma p φ) * X - 1

theorem xCubic_eq_sub (p : RealNorm) (φ : ℝ) :
    xCubic p φ = X ^ 3 - (C (3 * gamma p φ) * X + 1) := by
  simp only [xCubic]; ring

theorem xCubic_tail_natDegree (p : RealNorm) (φ : ℝ) :
    (C (3 * gamma p φ) * X + (1 : ℂ[X])).natDegree ≤ 1 := by
  have h1 : (C (3 * gamma p φ) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h0 : (1 : ℂ[X]).natDegree = 0 := natDegree_one
  exact (natDegree_add_le _ _).trans (sup_le h1 (h0.trans_le (by norm_num)))

theorem xCubic_tail_degree_lt (p : RealNorm) (φ : ℝ) :
    degree (C (3 * gamma p φ) * X + (1 : ℂ[X])) < 3 := by
  have hle := xCubic_tail_natDegree p φ
  have hdeg : degree (C (3 * gamma p φ) * X + 1) ≤ 1 :=
    degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hle)
  exact lt_of_le_of_lt hdeg (by simp)

theorem xCubic_monic (p : RealNorm) (φ : ℝ) : (xCubic p φ).Monic := by
  rw [xCubic_eq_sub]
  exact monic_X_pow_sub (xCubic_tail_degree_lt p φ)

theorem xCubic_natDegree (p : RealNorm) (φ : ℝ) :
    (xCubic p φ).natDegree = 3 := by
  have hdeg : degree (xCubic p φ) = 3 := by
    have hlt : degree (C (3 * gamma p φ) * X + (1 : ℂ[X])) <
        degree ((X : ℂ[X]) ^ 3) := by
      rw [degree_X_pow]
      exact xCubic_tail_degree_lt p φ
    rw [xCubic_eq_sub, degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  exact natDegree_eq_of_degree_eq_some hdeg

theorem xCubic_splits (p : RealNorm) (φ : ℝ) :
    Splits (RingHom.id ℂ) (xCubic p φ) :=
  IsAlgClosed.splits _

theorem xCubic_card (p : RealNorm) (φ : ℝ) :
    Multiset.card (xCubic p φ).roots = 3 := by
  have hmap := natDegree_eq_card_roots' (xCubic_splits p φ)
  simpa [Polynomial.map_id, xCubic_natDegree p φ] using hmap.symm

/-- Each normalized fibre root is a root of the depressed cubic. -/
theorem xOf_is_root {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hz : z ∈ (fiberPoly p φ).roots) (hPi : PiC p φ ≠ 0) :
    xOf p φ z ∈ (xCubic p φ).roots := by
  have hid := xOf_cubic (p := p) (φ := φ) (z := z)
    (by simpa [fiberPoly] using hz) hPi
  have heval : eval (xOf p φ z) (xCubic p φ) = 0 := by
    simp only [xCubic, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    linear_combination hid
  exact (mem_roots (xCubic_monic p φ).ne_zero).2 heval

end LeanEhpD3.CoareaVieta
