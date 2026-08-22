import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Lemma A — the derivative cubic `u³ + 3 A u² = 27 PiC`
-/

namespace LeanEhpD3.CoareaLemmaA

open Polynomial Complex
open LeanEhpD3.Coarea LeanEhpD3.Geometric LeanEhpD3.TheoremZ

/-- Linear coefficient as a complex number. -/
noncomputable def Aℂ (p : RealNorm) : ℂ := (cardanoA p : ℂ)

/-- Fibre right-hand side `μ = λ + β₀`. -/
noncomputable def mu (p : RealNorm) (φ : ℝ) : ℂ :=
  lam φ + (p.β₀ : ℂ)

theorem cardanoA_cube (p : RealNorm) :
    (cardanoA p : ℝ) ^ 3 = 27 * p.κ ^ 2 := by
  simp only [cardanoA]
  have hκ : 0 ≤ p.κ := p.hκ
  have hpow : (p.κ ^ ((2 : ℝ) / 3)) ^ 3 = p.κ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  calc (3 * p.κ ^ ((2 : ℝ) / 3)) ^ 3
      = 27 * (p.κ ^ ((2 : ℝ) / 3)) ^ 3 := by ring
    _ = 27 * p.κ ^ 2 := by rw [hpow]

theorem ofReal_beta0_sq (p : RealNorm) :
    (p.β₀ : ℂ) ^ 2 + 4 * (p.κ : ℂ) ^ 2 = 1 := by
  have hβ := beta0_sq p
  have hR : p.β₀ ^ 2 + 4 * p.κ ^ 2 = 1 := by
    rw [hβ]; ring
  rw [← ofReal_pow, ← ofReal_pow p.κ, ← ofReal_ofNat 4, ← ofReal_mul,
    ← ofReal_add, hR, ofReal_one]

/-- Each fibre point satisfies `z³ + A z = μ`. -/
theorem fibre_eq {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hz : z ∈ (cardanoPoly p - C (lam φ)).roots) :
    z ^ 3 + Aℂ p * z = mu p φ := by
  have heval : eval z (cardanoPoly p - C (lam φ)) = 0 :=
    (mem_roots'.1 hz).2
  simp only [cardanoPoly, eval_sub, eval_add, eval_pow, eval_X, eval_mul,
    eval_C] at heval
  simp only [Aℂ, mu]
  have hneg : ((-p.β₀ : ℝ) : ℂ) = - (p.β₀ : ℂ) := ofReal_neg _
  rw [hneg] at heval
  linear_combination heval

/-- Derivative value `u = p'(z) = 3 z² + A`. -/
noncomputable def uOf (p : RealNorm) (z : ℂ) : ℂ :=
  3 * z ^ 2 + Aℂ p

theorem eval_deriv (p : RealNorm) (z : ℂ) :
    eval z (derivative (cardanoPoly p)) = uOf p z := by
  have hX3 : derivative ((X : ℂ[X]) ^ 3) = C 3 * X ^ 2 := by
    rw [derivative_X_pow]; norm_num
  have hAX : derivative (C (cardanoA p : ℂ) * X) = C (cardanoA p : ℂ) := by
    rw [derivative_mul, derivative_C, derivative_X]; ring
  have hC : derivative (C ((-p.β₀ : ℝ) : ℂ)) = 0 := derivative_C
  simp only [cardanoPoly, derivative_add, hX3, hAX, hC, add_zero, uOf, Aℂ]
  simp [eval_add, eval_mul, eval_C, eval_pow, eval_X]

theorem mu_sq_eq_PiC (p : RealNorm) (φ : ℝ) :
    mu p φ ^ 2 + 4 * (p.κ : ℂ) ^ 2 = PiC p φ := by
  have hsum := vPlus_add_vMinus p
  have hprod := vPlus_mul_vMinus p
  have h1 := ofReal_beta0_sq p
  rw [PiC_expand, hsum, hprod]
  simp only [mu]
  have hneg : ((-p.β₀ : ℝ) : ℂ) = - (p.β₀ : ℂ) := ofReal_neg _
  rw [hneg]
  ring_nf
  linear_combination h1

/-- Algebraic identity: `u³ + 3 A u² = 27 PiC`. -/
theorem u_cubic_eq_PiC {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hz : z ∈ (cardanoPoly p - C (lam φ)).roots) :
    uOf p z ^ 3 + 3 * Aℂ p * uOf p z ^ 2 = 27 * PiC p φ := by
  have hz3 := fibre_eq hz
  have hμ : z ^ 3 = mu p φ - Aℂ p * z := by linear_combination hz3
  have hz4 : z ^ 4 = mu p φ * z - Aℂ p * z ^ 2 := by
    calc z ^ 4 = z * z ^ 3 := by ring
      _ = z * (mu p φ - Aℂ p * z) := by rw [hμ]
      _ = mu p φ * z - Aℂ p * z ^ 2 := by ring
  have hz6 : z ^ 6 = mu p φ ^ 2 - 2 * Aℂ p * mu p φ * z + Aℂ p ^ 2 * z ^ 2 := by
    calc z ^ 6 = z ^ 3 * z ^ 3 := by ring
      _ = (mu p φ - Aℂ p * z) * (mu p φ - Aℂ p * z) := by rw [hμ]
      _ = mu p φ ^ 2 - 2 * Aℂ p * mu p φ * z + Aℂ p ^ 2 * z ^ 2 := by ring
  have hexp :
      (3 * z ^ 2 + Aℂ p) ^ 3 + 3 * Aℂ p * (3 * z ^ 2 + Aℂ p) ^ 2 =
        27 * z ^ 6 + 54 * Aℂ p * z ^ 4 + 27 * Aℂ p ^ 2 * z ^ 2 +
          4 * Aℂ p ^ 3 := by ring
  have hA3 : Aℂ p ^ 3 = 27 * (p.κ : ℂ) ^ 2 := by
    simp only [Aℂ]
    have := cardanoA_cube p
    have hcast : ((cardanoA p : ℝ) : ℂ) ^ 3 =
        ((cardanoA p ^ 3 : ℝ) : ℂ) := by
      simp [ofReal_pow]
    rw [hcast, this]
    simp [ofReal_mul, ofReal_pow, ofReal_ofNat]
  simp only [uOf]
  rw [hexp, hz6, hz4]
  have hmuPi := mu_sq_eq_PiC p φ
  calc
    27 * (mu p φ ^ 2 - 2 * Aℂ p * mu p φ * z + Aℂ p ^ 2 * z ^ 2) +
        54 * Aℂ p * (mu p φ * z - Aℂ p * z ^ 2) +
        27 * Aℂ p ^ 2 * z ^ 2 + 4 * Aℂ p ^ 3
        = 27 * mu p φ ^ 2 + 4 * Aℂ p ^ 3 := by ring
    _ = 27 * mu p φ ^ 2 + 4 * (27 * (p.κ : ℂ) ^ 2) := by rw [hA3]
    _ = 27 * (mu p φ ^ 2 + 4 * (p.κ : ℂ) ^ 2) := by ring
    _ = 27 * PiC p φ := by rw [hmuPi]

end LeanEhpD3.CoareaLemmaA
