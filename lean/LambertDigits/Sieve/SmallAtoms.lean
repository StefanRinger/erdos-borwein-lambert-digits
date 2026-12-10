import LambertDigits.Arithmetic.Model.ModelSmallPatternsCount
import LambertDigits.Arithmetic.Model.ModelSmallAtomsReduction
import LambertDigits.Arithmetic.Model.ModelAtomCharacterization
import LambertDigits.Arithmetic.Model.ModelProgressionNormalization
import LambertDigits.Sieve.AtomHelpersAtoms

/-! # Summing the relative sieve comparison over small atoms

The quantities and the core cutoff remain literally those of the 
`LambertDigits.Arithmetic.Model` library. In particular, the arithmetic atoms are not subsequently
renormalized. The pointwise sieve bound is an explicit input to the first
theorems; this input must not be confused with a proof of the sieve theorem.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve

open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelLargeAtoms

/-- A relative error costs only its reference mass. For the absolute error,
the number of actually admissible small patterns suffices.
The statement needs no arithmetic large-atom moment. -/
theorem small_atom_deviation_le_atomwise (N : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (δ E : ℝ) (hδ : 0 ≤ δ)
    (hAtom : ∀ v : ↥P → Offset T → ℕ,
      (∀ p, admissibleRow (v p)) →
      core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ) →
      |(arithmeticPrimePatternsLaw N Q T P s hS).mass v -
        (referencePrimePatternsLaw T P hpos).mass v| ≤
      δ * (referencePrimePatternsLaw T P hpos).mass v + E) :
    smallAtomDeviation N Q T P s hS hpos ≤ δ +
      (((patternsSupport (I := Offset T) (J := ↥P)).filter
        (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))).card : ℝ) * E := by
  let A := (patternsSupport (I := Offset T) (J := ↥P)).filter
    (fun v => core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ))
  have hMass : (∑ v ∈ A, (referencePrimePatternsLaw T P hpos).mass v) ≤ 1 := by
    calc
      _ ≤ ∑ v ∈ patternsSupport, (referencePrimePatternsLaw T P hpos).mass v :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun v _ _ => (referencePrimePatternsLaw T P hpos).nonneg v)
      _ = 1 := (prime_patterns_support_normalized N Q T P s hS hpos hdiam).2
  rw [small_atom_deviation_eq_finite_sum N Q T P s hS hpos hdiam]
  change (∑ v ∈ A, _) ≤ δ + (A.card : ℝ) * E
  calc
    _ ≤ ∑ v ∈ A, (δ * (referencePrimePatternsLaw T P hpos).mass v + E) := by
      apply sum_le_sum
      intro v hv
      exact hAtom v ((mem_patterns_support_iff v).mp (mem_filter.mp hv).1)
        (mem_filter.mp hv).2
    _ = δ * (∑ v ∈ A, (referencePrimePatternsLaw T P hpos).mass v) +
        (A.card : ℝ) * E := by rw [sum_add_distrib, ← mul_sum]; simp
    _ ≤ δ + (A.card : ℝ) * E := by
      exact add_le_add ((mul_le_mul_of_nonneg_left hMass hδ).trans_eq (mul_one δ)) le_rfl

/-- The algebraic combination of the atom count and absolute sieve error;
it gives exactly the printed exponent `2R+1`. -/
theorem small_atoms_absolute_error (N : ℝ) (Q R : ℕ)
    (hN : Real.exp 2 ≤ N) :
    (N ^ (1 / 2 : ℝ) * (2 * Real.log N) ^ R) *
      (3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (R + 1)) ≤
      3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * R + 1) := by
  have hN0 : 0 < N := (Real.exp_pos 2).trans_le hN
  have hlog : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    exact (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 2)).trans hN
  have hlogpow : Real.log N ^ (R + 1) ≤ (2 * Real.log N) ^ (R + 1) :=
    pow_le_pow_left₀ hlog (by linarith) _
  have hpow : N ^ (1 / 2 : ℝ) * N ^ (-3 / 4 : ℝ) = N ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add hN0]
    norm_num
  calc
    _ = 3 * (Q : ℝ) * (N ^ (1 / 2 : ℝ) * N ^ (-3 / 4 : ℝ)) *
        ((2 * Real.log N) ^ R * Real.log N ^ (R + 1)) := by ring
    _ ≤ 3 * (Q : ℝ) * (N ^ (1 / 2 : ℝ) * N ^ (-3 / 4 : ℝ)) *
        ((2 * Real.log N) ^ R * (2 * Real.log N) ^ (R + 1)) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hlogpow (pow_nonneg (by positivity) _)
      · positivity
    _ = _ := by
      rw [hpow, ← pow_add]
      congr 2 <;> omega

/-- The entire passage from the pointwise relative atom comparison to
`wcrt:small`. The sole arithmetic hypothesis `hAtom` is visible in the
theorem statement; all summation and counting errors are established. -/
theorem small_atom_deviation_le_paper_of_atoms (N xi : ℝ) (Q : ℕ)
    (T P : Finset ℕ) (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hP : ∀ p ∈ P, p.Prime) (hN : Real.exp 2 ≤ N)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (hAtom : ∀ v : ↥P → Offset T → ℕ,
      (∀ p, admissibleRow (v p)) →
      core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ) →
      |(arithmeticPrimePatternsLaw N Q T P s hS).mass v -
        (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).pos)).mass v| ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) *
        (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).pos)).mass v +
        3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1)) :
    smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).pos) ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  have hN0 : 0 < N := (Real.exp_pos 2).trans_le hN
  have hlog : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    exact (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 2)).trans hN
  have hE : 0 ≤ 3 * (Q : ℝ) * N ^ (-3 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
    positivity
  apply (small_atom_deviation_le_atomwise N Q T P s hS
    (fun p => (hP p.val p.property).pos) hdiam _ _ (by positivity) hAtom).trans
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right (small_prime_patterns_card_paper T P hP N hN) hE).trans
    (small_atoms_absolute_error N Q T.card hN)

/-- The literal small-atom bound from the sieve counting error still to be
supplied. This adapter contains the entire arithmetic denominator,
atom mass and summation transfer. -/
theorem small_atom_deviation_le_paper_of_sieve (N xi : ℝ) (Q : ℕ)
    (T P : Finset ℕ) (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hQ : 0 < Q) (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N)
    (hxi : 0 ≤ xi) (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    (hSieb : ∀ v : ↥P → Offset T → ℕ,
      (∀ p, admissibleRow (v p)) →
      core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ) →
      |(((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) -
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v| ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) *
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v +
        N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1)) :
    smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).pos) ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  have hN2 : Real.exp 2 ≤ N :=
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 6)).trans hN
  apply small_atom_deviation_le_paper_of_atoms N xi Q T P s hS hP hN2 hdiam
  intro v hv hc
  exact prime_atom_deviation_le_of_sieve N xi Q T P s hS hQ hNQ hxi hP hdiam
    (sieve_error_six_le N T.card hN) v hv (hSieb v hv hc)

#print axioms small_atom_deviation_le_atomwise
#print axioms small_atoms_absolute_error
#print axioms small_atom_deviation_le_paper_of_atoms
#print axioms small_atom_deviation_le_paper_of_sieve

end LambertDigits.Sieve
