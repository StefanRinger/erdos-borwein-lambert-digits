import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternLocal

/-!
# The actual CRT remainder for every exact-pattern sieve intersection

The selected-prime condition and every extra bad-prime condition are
counted simultaneously. A selected prime in the extra intersection uses
modulus p^2; it is never incorrectly treated as an unrestricted p-hit.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry

variable (G : PrimePatternGeometry)

noncomputable def constraintIndex (S : Finset ℕ) : Finset (Option ℕ) :=
  insert none ((G.selected ∪ S).image some)

def constraintModulus (S : Finset ℕ) : Option ℕ → ℕ
  | none => G.modulus
  | some p => G.localModulus S p

noncomputable def constraintResidues (S : Finset ℕ) : Option ℕ → Finset ℕ
  | none => {G.residue % G.modulus}
  | some p => G.localResidues S p

@[simp] theorem mem_constraintIndex_none (S : Finset ℕ) : none ∈ G.constraintIndex S := by
  simp [constraintIndex]

@[simp] theorem mem_constraintIndex_some (S : Finset ℕ) (p : ℕ) :
    some p ∈ G.constraintIndex S ↔ p ∈ G.selected ∪ S := by
  simp [constraintIndex]

theorem constraintModulus_ne_zero (S : Finset ℕ) (hS : S ⊆ G.primes) :
    ∀ i ∈ G.constraintIndex S, G.constraintModulus S i ≠ 0 := by
  intro i hi
  cases i with
  | none => exact G.modulus_pos.ne'
  | some p =>
    have hp := (union_subset G.selected_subset hS) ((G.mem_constraintIndex_some S p).mp hi)
    exact (G.localModulus_pos S hp).ne'

theorem constraintModuli_pairwise (S : Finset ℕ) (hS : S ⊆ G.primes) :
    Set.Pairwise (↑(G.constraintIndex S) : Set (Option ℕ))
      (fun i j => Nat.Coprime (G.constraintModulus S i) (G.constraintModulus S j)) := by
  intro i hi j hj hne
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some p =>
      have hp := (union_subset G.selected_subset hS) ((G.mem_constraintIndex_some S p).mp hj)
      exact (G.coprime p hp).pow_right _
  | some p =>
    have hp := (union_subset G.selected_subset hS) ((G.mem_constraintIndex_some S p).mp hi)
    cases j with
    | none => exact ((G.coprime p hp).pow_right _).symm
    | some q =>
      have hq := (union_subset G.selected_subset hS) ((G.mem_constraintIndex_some S q).mp hj)
      exact Nat.coprime_pow_primes _ _ (G.prime p hp) (G.prime q hq)
        (fun hpq => hne (congrArg some hpq))

theorem constraintResidues_subset (S : Finset ℕ) (hS : S ⊆ G.primes) :
    ∀ i ∈ G.constraintIndex S,
      G.constraintResidues S i ⊆ range (G.constraintModulus S i) := by
  intro i hi
  cases i with
  | none => exact singleton_subset_iff.mpr (mem_range.mpr (Nat.mod_lt _ G.modulus_pos))
  | some p => exact G.localResidues_subset S hS ((G.mem_constraintIndex_some S p).mp hi)

theorem constraint_conditions_iff (S : Finset ℕ) (hS : S ⊆ G.primes) (n : ℕ) :
    (∀ i ∈ G.constraintIndex S,
      n % G.constraintModulus S i ∈ G.constraintResidues S i) ↔
        G.basePattern n ∧ S ⊆ G.badPrimes n := by
  constructor
  · intro h
    have hQ : Nat.ModEq G.modulus n G.residue := by
      have hh := h none (G.mem_constraintIndex_none S)
      simpa only [constraintModulus, constraintResidues, mem_singleton, Nat.ModEq] using hh
    have hloc (p : ℕ) (hp : p ∈ G.selected ∪ S) :=
      (G.local_condition_iff S hS n p hp).mp
        (h (some p) ((G.mem_constraintIndex_some S p).mpr hp))
    refine ⟨⟨hQ, fun p hp => (hloc p (mem_union_left S hp)).1 hp⟩, ?_⟩
    intro p hp
    exact mem_filter.mpr ⟨hS hp, (hloc p (mem_union_right G.selected hp)).2 hp⟩
  · rintro ⟨hb, hbad⟩ i hi
    cases i with
    | none =>
      simpa only [constraintModulus, constraintResidues, mem_singleton, Nat.ModEq] using hb.1
    | some p =>
      apply (G.local_condition_iff S hS n p ((G.mem_constraintIndex_some S p).mp hi)).mpr
      exact ⟨hb.2 p, fun hp => (mem_filter.mp (hbad hp)).2⟩

theorem prod_localModulus (S : Finset ℕ) :
    (∏ p ∈ G.selected ∪ S, G.localModulus S p) =
      (∏ p ∈ G.selected, p) * ∏ p ∈ S, p := by
  simp only [localModulus, localExponent, pow_add]
  have he (p : ℕ) :
      p ^ (if p ∈ G.selected then 1 else 0) * p ^ (if p ∈ S then 1 else 0) =
        (if p ∈ G.selected then p else 1) * (if p ∈ S then p else 1) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem]
  simp

theorem prod_constraintModulus (S : Finset ℕ) :
    (∏ i ∈ G.constraintIndex S, G.constraintModulus S i) =
      G.modulus * (∏ p ∈ G.selected, p) * ∏ p ∈ S, p := by
  unfold constraintIndex
  rw [prod_insert (by simp)]
  rw [prod_image (by intro a _ b _ h; exact Option.some.inj h)]
  simp only [constraintModulus, G.prod_localModulus S]
  ring

theorem prod_card_constraintResidues (S : Finset ℕ) (hS : S ⊆ G.primes) :
    (∏ i ∈ G.constraintIndex S, (G.constraintResidues S i).card) =
      ∏ p ∈ S, G.localMultiplicity p := by
  unfold constraintIndex
  rw [prod_insert (by simp)]
  rw [prod_image (by intro a _ b _ h; exact Option.some.inj h)]
  simp only [constraintResidues, card_singleton, one_mul]
  calc
    _ = ∏ p ∈ G.selected ∪ S, G.localMultiplicity p := by
      apply prod_congr rfl
      intro p hp
      exact G.card_localResidues S ((union_subset G.selected_subset hS) hp)
    _ = _ := by
      symm
      apply prod_subset subset_union_right
      intro p hp hnot
      have hd := (mem_union.mp hp).resolve_right hnot
      simp only [localMultiplicity, if_pos hd]

noncomputable def intersectionCount (N : ℕ) (S : Finset ℕ) : ℕ :=
  ((Ioc N (2 * N)).filter (fun n => G.basePattern n ∧ S ⊆ G.badPrimes n)).card

/-- Literal arithmetic counting, including all selected-prime square conditions.
The absolute error is at most the actual number of CRT residue fibers. -/
theorem intersectionCount_error (N : ℕ) (S : Finset ℕ) (hS : S ⊆ G.primes) :
    |(G.intersectionCount N S : ℝ) -
      ((N : ℝ) / (G.modulus * (∏ p ∈ G.selected, p) * ∏ p ∈ S, p)) *
        (∏ p ∈ S, G.localMultiplicity p)| ≤ (∏ p ∈ S, G.localMultiplicity p) := by
  have hh := crt_sieve_intersection_count_error N (G.constraintIndex S)
    (G.constraintModulus S) (G.constraintResidues S) (G.constraintModulus_ne_zero S hS)
    (G.constraintModuli_pairwise S hS) (G.constraintResidues_subset S hS)
  simp only [G.constraint_conditions_iff S hS, G.prod_constraintModulus S,
    G.prod_card_constraintResidues S hS] at hh
  simpa only [intersectionCount, Nat.cast_mul] using hh

end LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry
