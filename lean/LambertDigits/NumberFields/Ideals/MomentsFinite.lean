import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Real.Basic

/-! # Exact inversion of a distribution supported on finitely many integer values

a distribution on the possible fixed-point counts
`0,...,n` is determined by its first `n+1` power moments. The extracting
polynomials and their coefficients are the actual Lagrange basis.
No positivity assumption is needed for this finite linear identity.
-/
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Ideals

/-- The possible fixed-point counts for an action on `n` roots. -/
abbrev CountValue (n : ℕ) := Fin (n + 1)

/-- The `k`th power moment, including the total mass at `k=0`. -/
def finiteMoment {n : ℕ} (mass : CountValue n → ℝ) (k : ℕ) : ℝ :=
  ∑ j : CountValue n, mass j * (j.val : ℝ) ^ k

/-- The polynomial which is one at `f` and zero at all other possible counts. -/
def countExtractor {n : ℕ} (f : CountValue n) : ℝ[X] :=
  Lagrange.basis univ (fun j : CountValue n => (j.val : ℝ)) f

/-- The explicit finite moment coefficient for the class `f`. -/
def countExtractorCoeff {n : ℕ} (f k : CountValue n) : ℝ :=
  (countExtractor f).coeff k.val

theorem countValue_cast_injective (n : ℕ) :
    Function.Injective (fun j : CountValue n => (j.val : ℝ)) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

/-- The exact zero-one evaluation, also at the endpoint `f=0`. -/
theorem countExtractor_eval {n : ℕ} (f j : CountValue n) :
    (countExtractor f).eval (j.val : ℝ) = if j = f then 1 else 0 := by
  by_cases h : j = f
  · rw [if_pos h]
    subst j
    exact Lagrange.eval_basis_self (countValue_cast_injective n).injOn (mem_univ f)
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (v := fun j : CountValue n => (j.val : ℝ))
      (Ne.symm h) (mem_univ j)

/-- Exactly `n+1` moments suffice, since each extractor has degree `n`. -/
theorem countExtractor_natDegree {n : ℕ} (f : CountValue n) :
    (countExtractor f).natDegree = n := by
  simpa only [countExtractor, card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    using Lagrange.natDegree_basis (countValue_cast_injective n).injOn (mem_univ f)

/-- The finite coefficient expansion is exactly the class indicator. -/
theorem countExtractor_expansion {n : ℕ} (f j : CountValue n) :
    (∑ k : CountValue n, countExtractorCoeff f k * (j.val : ℝ) ^ k.val) =
      if j = f then 1 else 0 := by
  have hdeg : (countExtractor f).natDegree < n + 1 := by
    rw [countExtractor_natDegree]
    omega
  rw [← countExtractor_eval f j]
  calc
    _ = ∑ k ∈ range (n+1), (countExtractor f).coeff k * (j.val : ℝ) ^ k := by
      rw [sum_fin_eq_sum_range]
      apply sum_congr rfl
      intro k hk
      simp only [mem_range.mp hk, dite_true, countExtractorCoeff]
    _ = _ := (Polynomial.eval_eq_sum_range' hdeg (j.val : ℝ)).symm

/-- exact extraction of every finite class mass
from the first `n+1` moments of the original distribution.
-/
theorem finiteMoment_extract {n : ℕ} (mass : CountValue n → ℝ) (f : CountValue n) :
    mass f = ∑ k : CountValue n, countExtractorCoeff f k * finiteMoment mass k.val := by
  simp only [finiteMoment, mul_sum]
  rw [sum_comm]
  calc
    mass f = ∑ j : CountValue n, mass j * (if j = f then 1 else 0) := by simp
    _ = ∑ j : CountValue n, ∑ k : CountValue n,
        countExtractorCoeff f k * (mass j * (j.val : ℝ) ^ k.val) := by
      apply sum_congr rfl
      intro j hj
      rw [← countExtractor_expansion f j, mul_sum]
      apply sum_congr rfl
      intro k hk
      ring

/-- equality of the first `n+1` moments gives
equality of the full finite signed distributions.
-/
theorem finiteMoment_ext {n : ℕ} {mass law : CountValue n → ℝ}
    (h : ∀ k : CountValue n, finiteMoment mass k.val = finiteMoment law k.val) :
    mass = law := by
  funext f
  rw [finiteMoment_extract mass f, finiteMoment_extract law f]
  simp only [h]

/-- Exact error extraction, with the same coefficients at every scale. -/
theorem finiteMoment_extract_error {n : ℕ} (mass law : CountValue n → ℝ)
    (scale : ℝ) (f : CountValue n) :
    mass f - law f * scale =
      ∑ k : CountValue n, countExtractorCoeff f k *
        (finiteMoment mass k.val - finiteMoment law k.val * scale) := by
  rw [finiteMoment_extract mass f, finiteMoment_extract law f, sum_mul,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  ring

/-- A finite weighted source induces its literal distribution of counts. -/
def finiteCountMass {ι : Type*} [Fintype ι] {n : ℕ}
    (weight : ι → ℝ) (value : ι → CountValue n) (f : CountValue n) : ℝ :=
  ∑ i : ι, if value i = f then weight i else 0

/-- The grouped finite distribution has the actual original power moments. -/
theorem finiteCountMass_moment {ι : Type*} [Fintype ι] {n : ℕ}
    (weight : ι → ℝ) (value : ι → CountValue n) (k : ℕ) :
    finiteMoment (finiteCountMass weight value) k =
      ∑ i : ι, weight i * ((value i).val : ℝ) ^ k := by
  simp only [finiteMoment, finiteCountMass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [ite_mul, zero_mul]
  simp

#print axioms finiteMoment_extract
#print axioms finiteMoment_ext
#print axioms finiteMoment_extract_error
#print axioms finiteCountMass_moment
end LambertDigits.NumberFields.Ideals
