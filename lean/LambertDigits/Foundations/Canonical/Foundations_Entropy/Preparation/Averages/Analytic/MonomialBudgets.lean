import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.SymmetricBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Summing the CRT monomial budgets

Lemma bounds the total rounding error by an Euler-product majorant. Indexing
monomials by subsets avoids a separate squarefree-integer enumeration: each
allowed subset appears at most once and its modulus is at most the cutoff.
-/

open Finset

namespace LambertDigits.Averages

/-- The indexed form of the monomial-budget bound permits arbitrary coordinate
types in the independent model of Lemma. Its total budget is at most
`Q * exp(G * ∑ 1/q)`.
-/
theorem sum_indexedMonomialBudgets_le_exp {ι : Type*} (q : ι → ℕ)
    (P : Finset ι) (A : Finset (Finset ι))
    (G Q : ℝ) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hP : ∀ p ∈ P, 0 < q p) (hA : A ⊆ P.powerset)
    (hmod : ∀ E ∈ A, (∏ p ∈ E, (q p : ℝ)) ≤ Q) :
    (∑ E ∈ A, G ^ E.card) ≤ Q * Real.exp (G * ∑ p ∈ P, (1 : ℝ) / q p) := by
  classical
  have hx : ∀ p ∈ P, 0 ≤ G / (q p : ℝ) := fun p hp =>
    div_nonneg hG (Nat.cast_nonneg (q p))
  have hterm : ∀ E ∈ A, G ^ E.card ≤ Q * ∏ p ∈ E, G / (q p : ℝ) := by
    intro E hE
    have hEP : E ⊆ P := mem_powerset.mp (hA hE)
    have hprod : (∏ p ∈ E, G / (q p : ℝ)) * (∏ p ∈ E, (q p : ℝ)) = G ^ E.card := by
      rw [← prod_mul_distrib]
      calc
        (∏ p ∈ E, G / (q p : ℝ) * q p) = ∏ _p ∈ E, G := by
          refine prod_congr rfl fun p hp => ?_
          exact div_mul_cancel₀ G (by exact_mod_cast (hP p (hEP hp)).ne')
        _ = G ^ E.card := prod_const G
    rw [← hprod]
    exact (mul_le_mul_of_nonneg_left (hmod E hE)
      (prod_nonneg fun p hp => hx p (hEP hp))).trans_eq (mul_comm _ _)
  have hsum : (∑ E ∈ A, ∏ p ∈ E, G / (q p : ℝ)) ≤ ∏ p ∈ P, (1 + G / (q p : ℝ)) := by
    rw [prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg hA fun E hE _ =>
      prod_nonneg fun p hp => hx p (mem_powerset.mp hE hp)
  calc
    (∑ E ∈ A, G ^ E.card) ≤ Q * ∑ E ∈ A, ∏ p ∈ E, G / (q p : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum hterm
    _ ≤ Q * ∏ p ∈ P, (1 + G / (q p : ℝ)) := mul_le_mul_of_nonneg_left hsum hQ
    _ ≤ Q * Real.exp (∑ p ∈ P, G / (q p : ℝ)) :=
      mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum P _ hx) hQ
    _ = Q * Real.exp (G * ∑ p ∈ P, (1 : ℝ) / q p) := by
      congr 2
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring

/-- The indexed monomial budget with a reciprocal-mass majorant gives the
exponential/logarithmic rounding factor in Lemma.
-/
theorem sum_indexedMonomialBudgets_le_log {ι : Type*} (q : ι → ℕ)
    (P : Finset ι) (A : Finset (Finset ι))
    (G Q C : ℝ) (hG : 0 ≤ G) (hQ : 1 < Q)
    (hP : ∀ p ∈ P, 0 < q p) (hA : A ⊆ P.powerset)
    (hmod : ∀ E ∈ A, (∏ p ∈ E, (q p : ℝ)) ≤ Q)
    (hmass : (∑ p ∈ P, (1 : ℝ) / q p) ≤ Real.log (Real.log Q) + C) :
    (∑ E ∈ A, G ^ E.card) ≤ Q * Real.exp (C * G) * (Real.log Q) ^ G := by
  classical
  calc
    (∑ E ∈ A, G ^ E.card) ≤ Q * Real.exp (G * ∑ p ∈ P, (1 : ℝ) / q p) :=
      sum_indexedMonomialBudgets_le_exp q P A G Q hG (by linarith) hP hA hmod
    _ ≤ Q * Real.exp (G * (Real.log (Real.log Q) + C)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmass hG)) (by linarith)
    _ = Q * Real.exp (C * G) * (Real.log Q) ^ G := by
      rw [Real.rpow_def_of_pos (Real.log_pos hQ),
        show G * (Real.log (Real.log Q) + C) =
          C * G + Real.log (Real.log Q) * G by ring, Real.exp_add]
      ring

/-- A finite family of distinct monomials of modulus at most `Q` has total budget
at most `Q * exp(G * ∑ 1/p)`, as needed in Lemma.
-/
theorem sum_monomialBudgets_le_exp (P : Finset ℕ) (A : Finset (Finset ℕ))
    (G Q : ℝ) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hP : ∀ p ∈ P, 0 < p) (hA : A ⊆ P.powerset)
    (hmod : ∀ E ∈ A, (∏ p ∈ E, (p : ℝ)) ≤ Q) :
    (∑ E ∈ A, G ^ E.card) ≤ Q * Real.exp (G * ∑ p ∈ P, (1 : ℝ) / p) :=
  sum_indexedMonomialBudgets_le_exp id P A G Q hG hQ hP hA hmod

/-- Inserting the reciprocal-prime majorant gives exactly the exponential/logarithmic
factor in the rounding term of Lemma.
-/
theorem sum_monomialBudgets_le_log (P : Finset ℕ) (A : Finset (Finset ℕ))
    (G Q C : ℝ) (hG : 0 ≤ G) (hQ : 1 < Q)
    (hP : ∀ p ∈ P, 0 < p) (hA : A ⊆ P.powerset)
    (hmod : ∀ E ∈ A, (∏ p ∈ E, (p : ℝ)) ≤ Q)
    (hmass : (∑ p ∈ P, (1 : ℝ) / p) ≤ Real.log (Real.log Q) + C) :
    (∑ E ∈ A, G ^ E.card) ≤ Q * Real.exp (C * G) * (Real.log Q) ^ G :=
  sum_indexedMonomialBudgets_le_log id P A G Q C hG hQ hP hA hmod hmass

end LambertDigits.Averages
