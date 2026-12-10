import LambertDigits.Rates.Pisot.FinitePartition
import Mathlib.Data.Fintype.Pigeonhole

/-! # Terminating finite searches for the Parry endpoint orbit

`lem:parry-mixing`: a first repeated exact endpoint gives the complete
finite orbit and the actual cut set. The predicates require exact equality.
-/

noncomputable section
open Finset Set LambertDigits.Pisot.Geometry LambertDigits.Rates.Pisot
open scoped Classical
namespace LambertDigits.Pisot.Rates

/-- A finite forward orbit has a repeated value at two strictly ordered indices. -/
theorem exists_orbit_repeat {α : Type*} (f : α → α) (x : α)
    (hf : (Set.range (fun n : ℕ => f^[n] x)).Finite) :
    ∃ k : ℕ, ∃ j < k, f^[k] x = f^[j] x := by
  letI : Fintype (Set.range (fun n : ℕ => f^[n] x)) := hf.fintype
  let u : ℕ → Set.range (fun n : ℕ => f^[n] x) := fun n => ⟨f^[n] x, n, rfl⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite u
  have he' : f^[i] x = f^[j] x := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨j, i, h, he'.symm⟩
  · exact ⟨i, j, h, he'⟩

/-- Every later endpoint is already present before any repeated index. -/
theorem orbit_mem_prefix_of_repeat {α : Type*} (f : α → α) (x : α)
    {j k : ℕ} (hjk : j < k) (hrep : f^[k] x = f^[j] x) :
    ∀ n : ℕ, ∃ a < k, f^[n] x = f^[a] x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · exact ⟨n, hn, rfl⟩
    · have hkn : k ≤ n := le_of_not_gt hn
      have hsm : n - k + j < n := by omega
      obtain ⟨a, ha, hea⟩ := ih (n - k + j) hsm
      refine ⟨a, ha, ?_⟩
      have hn' : n = (n - k) + k := by omega
      rw [hn', Function.iterate_add_apply, hrep]
      simpa only [Function.iterate_add_apply] using hea

/-- The literal least repeated endpoint index. -/
def endpointRepeatIndex {β : ℝ} (hβ : IsPisot β) : ℕ :=
  Nat.find (exists_orbit_repeat (betaMap β) 1 (endpointOrbit_finite hβ))

/-- The least-index search terminates and returns an earlier equal endpoint. -/
theorem endpointRepeatIndex_spec {β : ℝ} (hβ : IsPisot β) :
    ∃ j < endpointRepeatIndex hβ,
      (betaMap β)^[endpointRepeatIndex hβ] 1 = (betaMap β)^[j] 1 :=
  Nat.find_spec (exists_orbit_repeat (betaMap β) 1 (endpointOrbit_finite hβ))

/-- No earlier search stage already repeats an endpoint. -/
theorem endpointRepeatIndex_minimal {β : ℝ} (hβ : IsPisot β) {k : ℕ}
    (hk : k < endpointRepeatIndex hβ) :
    ¬ ∃ j < k, (betaMap β)^[k] 1 = (betaMap β)^[j] 1 :=
  Nat.find_min (exists_orbit_repeat (betaMap β) 1 (endpointOrbit_finite hβ)) hk

/-- The full endpoint orbit is the computed finite prefix up to the first repeat. -/
theorem endpointOrbit_eq_prefix {β : ℝ} (hβ : IsPisot β) :
    (endpointOrbit_finite hβ).toFinset =
      (range (endpointRepeatIndex hβ)).image (fun n => (betaMap β)^[n] (1 : ℝ)) := by
  obtain ⟨j, hj, he⟩ := endpointRepeatIndex_spec hβ
  ext z
  constructor
  · intro hz
    obtain ⟨n, rfl⟩ := (endpointOrbit_finite hβ).mem_toFinset.mp hz
    obtain ⟨a, ha, hea⟩ := orbit_mem_prefix_of_repeat (betaMap β) 1 hj he n
    exact mem_image.mpr ⟨a, mem_range.mpr ha, hea.symm⟩
  · intro hz
    obtain ⟨n, _, rfl⟩ := mem_image.mp hz
    exact (endpointOrbit_finite hβ).mem_toFinset.mpr ⟨n, rfl⟩

/-- `lem:parry-mixing`: the original actual partition is exactly the finite search output.
-/
theorem pisotCuts_eq_prefix {β : ℝ} (hβ : IsPisot β) :
    pisotCuts hβ = insert 0
      (((range (endpointRepeatIndex hβ)).image (fun n => (betaMap β)^[n] (1 : ℝ))) ∪ digitCuts β) := by
  rw [pisotCuts, endpointOrbit_eq_prefix hβ]

/-- A repeated endpoint gives exact eventual periodicity, with no numerical approximation. -/
theorem endpoint_periodic_after_repeat {β : ℝ} {j l : ℕ}
    (he : (betaMap β)^[j+l] (1 : ℝ) = (betaMap β)^[j] 1) (n : ℕ) :
    (betaMap β)^[j+n+l] (1 : ℝ) = (betaMap β)^[j+n] 1 := by
  have hh := congrArg ((betaMap β)^[n]) he
  simpa only [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using hh

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.exists_orbit_repeat
#print axioms LambertDigits.Pisot.Rates.orbit_mem_prefix_of_repeat
#print axioms LambertDigits.Pisot.Rates.endpointRepeatIndex_spec
#print axioms LambertDigits.Pisot.Rates.endpointRepeatIndex_minimal
#print axioms LambertDigits.Pisot.Rates.endpointOrbit_eq_prefix
#print axioms LambertDigits.Pisot.Rates.pisotCuts_eq_prefix
#print axioms LambertDigits.Pisot.Rates.endpoint_periodic_after_repeat
