import LambertDigits.Rates.Enumeration.Search
import LambertDigits.Normality.Divergence.Class
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A mass crossing from an enumeration of active primes

The active reciprocal sum diverges. Every finite set of active primes is
contained in a finite prefix of the supplied enumeration, so the rational
search terminates. The resulting natural cutoff is computed by `Nat.find`;
no numerical cutoff is selected from a qualitative existence theorem.
-/

open scoped BigOperators

namespace LambertDigits.Rates.Enumeration

/-- `thm:rate`: the rational prefix mass has its literal real interpretation. -/
theorem rationalMass_cast (e : ℕ → ℕ) (n : ℕ) :
    (rationalMass e n : ℝ) =
      2 + ∑ p ∈ enumerationPrefix e n, (p : ℝ)⁻¹ := by
  simp [rationalMass]

/-- `thm:rate`: every finite active-prime cutoff is contained in an enumeration prefix. -/
theorem activeMass_le_prefixMass {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (X : ℝ) :
    ∃ n : ℕ, LambertDigits.Normality.Divergence.activeMass P X ≤ (rationalMass e n : ℝ) := by
  classical
  let s := (⌊X⌋₊).primesLE.filter (fun p => p ∈ P)
  obtain ⟨n, hn⟩ := finiteSubset_enumerationPrefix he s
    (fun p hp => (Finset.mem_filter.mp hp).2)
  refine ⟨n, ?_⟩
  rw [rationalMass_cast]
  unfold LambertDigits.Normality.Divergence.activeMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  apply add_le_add (le_refl (2 : ℝ))
  exact Finset.sum_le_sum_of_subset_of_nonneg hn
    (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- `thm:rate`: active-prime divergence proves termination of the rational search. -/
theorem massSearchTerminates_of_divergence {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) :
    MassSearchTerminates e := by
  intro m
  obtain ⟨X, hX⟩ := LambertDigits.Normality.Divergence.activeMass_unbounded hdiv (m : ℝ)
  obtain ⟨n, hn⟩ := activeMass_le_prefixMass he X
  refine ⟨n, ?_⟩
  have hreal : (m : ℝ) ≤ (rationalMass e n : ℝ) := hX.le.trans hn
  exact_mod_cast hreal

/-- `thm:rate`: all distinct enumerated primes lie below the computed prime cutoff. -/
theorem prefixMass_le_activeMass {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (hprime : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    (rationalMass e n : ℝ) ≤ LambertDigits.Normality.Divergence.activeMass P (primeCutoff e n : ℝ) := by
  classical
  rw [rationalMass_cast]
  unfold LambertDigits.Normality.Divergence.activeMass LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  rw [Nat.floor_natCast]
  apply add_le_add (le_refl (2 : ℝ))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpP := mem_of_mem_enumerationPrefix he hp
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨le_primeCutoff hp, hprime p hpP⟩, hpP⟩
  · intro p _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg p)

/-- `thm:rate`: the computable natural cutoff reaches the requested mass. -/
theorem massCutoff_spec {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (hprime : ∀ p ∈ P, Nat.Prime p)
    (h : MassSearchTerminates e) (m : ℕ) :
    (m : ℝ) ≤ LambertDigits.Normality.Divergence.activeMass P (massCutoff e h m : ℝ) := by
  have hreal : (m : ℝ) ≤ (rationalMass e (searchIndex e h m) : ℝ) := by
    exact_mod_cast searchIndex_spec e h m
  exact hreal.trans (prefixMass_le_activeMass he hprime _)

/-- `thm:rate`: the analytic real interface rounds the target upward before
calling the computable natural search. Only the real-input rounding is noncomputable. -/
noncomputable def realCrossing (e : ℕ → ℕ) (h : MassSearchTerminates e)
    (t : ℝ) : ℝ :=
  (massCutoff e h ⌈t⌉₊ : ℝ)

/-- `thm:rate`: the enumeration-derived crossing reaches every real target mass. -/
theorem realCrossing_spec {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (hprime : ∀ p ∈ P, Nat.Prime p)
    (h : MassSearchTerminates e) (t : ℝ) :
    t ≤ LambertDigits.Normality.Divergence.activeMass P (realCrossing e h t) := by
  exact (Nat.le_ceil t).trans (massCutoff_spec he hprime h ⌈t⌉₊)

/-- `thm:rate`: the actual crossing defined from an enumeration and divergence.
The termination proof is discharged internally, not retained as an extra assumption. -/
noncomputable def enumerationCrossing {P : Set ℕ} (e : ℕ → ℕ)
    (he : Set.range e = P) (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) : ℝ → ℝ :=
  realCrossing e (massSearchTerminates_of_divergence he hdiv)

/-- `thm:rate`: full real mass crossing from the enumerated active-prime set alone. -/
theorem enumerationCrossing_spec {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence P) (t : ℝ) :
    t ≤ LambertDigits.Normality.Divergence.activeMass P (enumerationCrossing e he hdiv t) :=
  realCrossing_spec he hprime _ t

end LambertDigits.Rates.Enumeration

#print axioms LambertDigits.Rates.Enumeration.rationalMass_cast
#print axioms LambertDigits.Rates.Enumeration.activeMass_le_prefixMass
#print axioms LambertDigits.Rates.Enumeration.massSearchTerminates_of_divergence
#print axioms LambertDigits.Rates.Enumeration.prefixMass_le_activeMass
#print axioms LambertDigits.Rates.Enumeration.massCutoff_spec
#print axioms LambertDigits.Rates.Enumeration.realCrossing_spec
#print axioms LambertDigits.Rates.Enumeration.enumerationCrossing_spec
