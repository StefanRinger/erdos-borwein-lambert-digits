import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range

/-!
# Rational mass search in an enumeration

The search for `thm:rate` uses the image of a finite enumeration prefix,
so repeated primes contribute only once. Every numerical definition in
this file is computable. The termination certificate is a proof argument;
the next file derives it from active-prime divergence.
-/

open scoped BigOperators

namespace LambertDigits.Rates.Enumeration

/-- `thm:rate`: distinct values in the first `n` terms of an enumeration. -/
def enumerationPrefix (e : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).image e

/-- `thm:rate`: the exact rational active mass of a finite enumeration prefix. -/
def rationalMass (e : ℕ → ℕ) (n : ℕ) : ℚ :=
  2 + ∑ p ∈ enumerationPrefix e n, (p : ℚ)⁻¹

/-- `thm:rate`: the rational search terminates for every natural target mass.
This property is proved from divergence in `massSearchTerminates_of_divergence`. -/
def MassSearchTerminates (e : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, (m : ℚ) ≤ rationalMass e n

/-- `thm:rate`: the least prefix passing a decidable rational comparison. -/
def searchIndex (e : ℕ → ℕ) (h : MassSearchTerminates e) (m : ℕ) : ℕ :=
  Nat.find (h m)

/-- `thm:rate`: the largest number seen in a finite prefix, or zero. -/
def primeCutoff (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (enumerationPrefix e n).sup id

/-- `thm:rate`: a natural prime cutoff computed by rational mass search. -/
def massCutoff (e : ℕ → ℕ) (h : MassSearchTerminates e) (m : ℕ) : ℕ :=
  primeCutoff e (searchIndex e h m)

/-- `thm:rate`: enumeration prefixes increase as finite sets. -/
theorem enumerationPrefix_monotone (e : ℕ → ℕ) : Monotone (enumerationPrefix e) := by
  intro m n hmn
  exact Finset.image_subset_image (Finset.range_mono hmn)

/-- `thm:rate`: every enumerated prefix element belongs to the enumerated set. -/
theorem mem_of_mem_enumerationPrefix {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) {n p : ℕ} (hp : p ∈ enumerationPrefix e n) : p ∈ P := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
  rw [← he]
  exact ⟨j, hj⟩

/-- `thm:rate`: any finite subset is eventually contained in an enumeration prefix.
Injectivity of the enumeration is not required. -/
theorem finiteSubset_enumerationPrefix {P : Set ℕ} {e : ℕ → ℕ}
    (he : Set.range e = P) (s : Finset ℕ) (hs : ∀ p ∈ s, p ∈ P) :
    ∃ n : ℕ, s ⊆ enumerationPrefix e n := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, Finset.empty_subset _⟩
  | @insert p s hps ih =>
      intro hs
      have hp : p ∈ Set.range e := by
        rw [he]
        exact hs p (Finset.mem_insert_self _ _)
      obtain ⟨j, hj⟩ := hp
      obtain ⟨n, hn⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      refine ⟨max n (j + 1), ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · apply Finset.mem_image.mpr
        exact ⟨j, Finset.mem_range.mpr
          ((Nat.lt_succ_self j).trans_le (le_max_right n (j + 1))), hj⟩
      · exact enumerationPrefix_monotone e (le_max_left n (j + 1)) (hn hq)

/-- `thm:rate`: every value in a finite prefix is below its computed cutoff. -/
theorem le_primeCutoff {e : ℕ → ℕ} {n p : ℕ}
    (hp : p ∈ enumerationPrefix e n) : p ≤ primeCutoff e n := by
  change id p ≤ (enumerationPrefix e n).sup id
  exact Finset.le_sup hp

/-- `thm:rate`: the computed search index meets the requested rational mass. -/
theorem searchIndex_spec (e : ℕ → ℕ) (h : MassSearchTerminates e) (m : ℕ) :
    (m : ℚ) ≤ rationalMass e (searchIndex e h m) :=
  Nat.find_spec (h m)

/-- `thm:rate`: no smaller prefix already passes the same rational test. -/
theorem searchIndex_min (e : ℕ → ℕ) (h : MassSearchTerminates e) (m n : ℕ)
    (hn : n < searchIndex e h m) : ¬ (m : ℚ) ≤ rationalMass e n :=
  Nat.find_min (h m) hn

end LambertDigits.Rates.Enumeration

#print axioms LambertDigits.Rates.Enumeration.enumerationPrefix_monotone
#print axioms LambertDigits.Rates.Enumeration.mem_of_mem_enumerationPrefix
#print axioms LambertDigits.Rates.Enumeration.finiteSubset_enumerationPrefix
#print axioms LambertDigits.Rates.Enumeration.le_primeCutoff
#print axioms LambertDigits.Rates.Enumeration.searchIndex_spec
#print axioms LambertDigits.Rates.Enumeration.searchIndex_min
