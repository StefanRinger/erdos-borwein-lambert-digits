import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternExact
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternCRT

/-! # Constructing the literal selected-prime geometry from every disjoint tuple -/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def tupleSelected (u : Finset ℕ) (d : u → Finset ℕ) : Finset ℕ :=
  univ.biUnion d

theorem mem_tupleSelected_iff (u : Finset ℕ) (d : u → Finset ℕ) (p : ℕ) :
    p ∈ tupleSelected u d ↔ ∃ j : u, p ∈ d j := by
  simp [tupleSelected]

noncomputable def tupleOwner (u : Finset ℕ) (d : u → Finset ℕ) (p : ℕ) : ℕ :=
  if hp : p ∈ tupleSelected u d then
    (Classical.choose ((mem_tupleSelected_iff u d p).mp hp)).val else 0

theorem tupleOwner_spec (u : Finset ℕ) (d : u → Finset ℕ) {p : ℕ}
    (hp : p ∈ tupleSelected u d) :
    ∃ j : u, tupleOwner u d p = j ∧ p ∈ d j := by
  refine ⟨Classical.choose ((mem_tupleSelected_iff u d p).mp hp), ?_,
    Classical.choose_spec ((mem_tupleSelected_iff u d p).mp hp)⟩
  simp only [tupleOwner, dif_pos hp]

theorem tupleOwner_mem (u : Finset ℕ) (d : u → Finset ℕ) {p : ℕ}
    (hp : p ∈ tupleSelected u d) : tupleOwner u d p ∈ u := by
  obtain ⟨j, hj, _hpj⟩ := tupleOwner_spec u d hp
  rw [hj]
  exact j.property

theorem tuple_selected_owner_iff (u : Finset ℕ) (d : u → Finset ℕ)
    (hd : ArithmeticSieveData.DisjointPattern u d) (p : ℕ) (j : u) :
    p ∈ tupleSelected u d ∧ tupleOwner u d p = j ↔ p ∈ d j := by
  constructor
  · rintro ⟨hp, hj⟩
    obtain ⟨k, hk, hpk⟩ := tupleOwner_spec u d hp
    have he : k = j := Subtype.ext (hk.symm.trans hj)
    simpa only [he] using hpk
  · intro hpj
    have hp : p ∈ tupleSelected u d := (mem_tupleSelected_iff u d p).mpr ⟨j, hpj⟩
    obtain ⟨k, hk, hpk⟩ := tupleOwner_spec u d hp
    have he : k = j := by
      by_contra hne
      exact (disjoint_left.mp (hd hne)) hpk hpj
    exact ⟨hp, hk.trans (congrArg Subtype.val he)⟩

noncomputable def primePatternOfTuple (Q a : ℕ) (u P : Finset ℕ)
    (d : u → Finset ℕ) (hQ : 0 < Q) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsub : ∀ j : u, d j ⊆ P)
    (hsmall : ∀ j ∈ u, ∀ p ∈ P, j < p)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p) : PrimePatternGeometry where
  modulus := Q
  residue := a
  shifts := u
  primes := P
  selected := tupleSelected u d
  owner := tupleOwner u d
  modulus_pos := hQ
  prime := hP
  selected_subset := by
    intro p hp
    obtain ⟨j, hj⟩ := (mem_tupleSelected_iff u d p).mp hp
    exact hsub j hj
  owner_mem := fun _ hp => tupleOwner_mem u d hp
  shift_lt := hsmall
  coprime := hcop

theorem assignedCore_primePatternOfTuple (Q a : ℕ) (u P : Finset ℕ)
    (d : u → Finset ℕ) (hQ : 0 < Q) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsub : ∀ j : u, d j ⊆ P)
    (hsmall : ∀ j ∈ u, ∀ p ∈ P, j < p)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hd : ArithmeticSieveData.DisjointPattern u d) (j : u) :
    (primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop).assignedCore j = d j := by
  ext p
  simp only [PrimePatternGeometry.assignedCore, primePatternOfTuple]
  constructor
  · intro hp
    exact (tuple_selected_owner_iff u d hd p j).mp (mem_filter.mp hp)
  · intro hp
    exact mem_filter.mpr ((tuple_selected_owner_iff u d hd p j).mpr hp)

theorem siftedCount_primePatternOfTuple (N Q a : ℕ) (u P : Finset ℕ)
    (d : u → Finset ℕ) (hQ : 0 < Q) (hP : ∀ p ∈ P, Nat.Prime p)
    (hsub : ∀ j : u, d j ⊆ P)
    (hsmall : ∀ j ∈ u, ∀ p ∈ P, j < p)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hd : ArithmeticSieveData.DisjointPattern u d) :
    (primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop).siftedCount N =
      exactPatternCount N Q a P u d := by
  rw [PrimePatternGeometry.siftedCount_eq_exactPatternCount]
  congr 1
  funext j
  exact assignedCore_primePatternOfTuple Q a u P d hQ hP hsub hsmall hcop hd j

theorem prod_tupleSelected (u : Finset ℕ) (d : u → Finset ℕ)
    (hd : ArithmeticSieveData.DisjointPattern u d) :
    (∏ p ∈ tupleSelected u d, p) = ∏ j : u, primeProduct (d j) := by
  unfold tupleSelected
  rw [prod_biUnion]
  · rfl
  · intro i _hi j _hj hne
    exact hd hne

theorem card_tupleSelected (u : Finset ℕ) (d : u → Finset ℕ)
    (hd : ArithmeticSieveData.DisjointPattern u d) :
    (tupleSelected u d).card = ∑ j : u, (d j).card := by
  unfold tupleSelected
  apply card_biUnion
  intro i _hi j _hj hne
  exact hd hne

end LambertDigits.Digits.Foundation.Resonant
