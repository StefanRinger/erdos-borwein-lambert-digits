import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveCRT
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FixedTupleSieve

/-!
# Local congruences for exact squarefree prime patterns

A selected prime imposes one divisibility condition, and its bad event is
divisibility by the square of that same prime. An unselected prime has one
bad residue for each shift. This is the arithmetic distinction responsible
for the local sieve densities 1/p and r/p, respectively.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def negativeResidue (m j : ℕ) : ℕ := (m - j % m) % m

theorem negativeResidue_lt {m : ℕ} (hm : 0 < m) (j : ℕ) : negativeResidue m j < m :=
  Nat.mod_lt _ hm

theorem negativeResidue_add_modEq_zero {m : ℕ} (hm : 0 < m) (j : ℕ) :
    Nat.ModEq m (negativeResidue m j + j) 0 := by
  have hj : j % m ≤ m := (Nat.mod_lt j hm).le
  have hsum : m - j % m + j % m = m := Nat.sub_add_cancel hj
  have h := (Nat.mod_modEq (m - j % m) m).add (Nat.mod_modEq j m).symm
  change Nat.ModEq m (negativeResidue m j + j) (m - j % m + j % m) at h
  rw [hsum] at h
  exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))

theorem dvd_add_iff_mod_eq_negativeResidue {m : ℕ} (hm : 0 < m) (n j : ℕ) :
    m ∣ n + j ↔ n % m = negativeResidue m j := by
  have hroot := negativeResidue_add_modEq_zero hm j
  constructor
  · intro h
    have hc := Nat.ModEq.add_right_cancel' j ((Nat.modEq_zero_iff_dvd.mpr h).trans hroot.symm)
    exact hc.trans (Nat.mod_eq_of_lt (negativeResidue_lt hm j))
  · intro h
    have hc : Nat.ModEq m n (negativeResidue m j) := by
      change n % m = negativeResidue m j % m
      rwa [Nat.mod_eq_of_lt (negativeResidue_lt hm j)]
    exact Nat.modEq_zero_iff_dvd.mp ((hc.add_right j).trans hroot)

theorem negativeResidue_injective_on_range {m : ℕ} (hm : 0 < m) :
    Set.InjOn (negativeResidue m) (↑(range m) : Set ℕ) := by
  intro i hi j hj hij
  have hi0 := negativeResidue_add_modEq_zero hm i
  have hj0 := negativeResidue_add_modEq_zero hm j
  rw [hij] at hi0
  have hh := Nat.ModEq.add_left_cancel' (negativeResidue m j) (hi0.trans hj0.symm)
  exact hh.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

structure PrimePatternGeometry where
  modulus : ℕ
  residue : ℕ
  shifts : Finset ℕ
  primes : Finset ℕ
  selected : Finset ℕ
  owner : ℕ → ℕ
  modulus_pos : 0 < modulus
  prime : ∀ p ∈ primes, Nat.Prime p
  selected_subset : selected ⊆ primes
  owner_mem : ∀ p ∈ selected, owner p ∈ shifts
  shift_lt : ∀ j ∈ shifts, ∀ p ∈ primes, j < p
  coprime : ∀ p ∈ primes, Nat.Coprime modulus p

namespace PrimePatternGeometry

variable (G : PrimePatternGeometry)

def basePattern (n : ℕ) : Prop :=
  Nat.ModEq G.modulus n G.residue ∧ ∀ p ∈ G.selected, p ∣ n + G.owner p

def badPrime (n p : ℕ) : Prop :=
  if p ∈ G.selected then p ^ 2 ∣ n + G.owner p else ∃ j ∈ G.shifts, p ∣ n + j

noncomputable def badPrimes (n : ℕ) : Finset ℕ := G.primes.filter (G.badPrime n)

def exactPattern (n : ℕ) : Prop := G.basePattern n ∧ G.badPrimes n = ∅

def localExponent (S : Finset ℕ) (p : ℕ) : ℕ :=
  (if p ∈ G.selected then 1 else 0) + (if p ∈ S then 1 else 0)

def localModulus (S : Finset ℕ) (p : ℕ) : ℕ := p ^ G.localExponent S p

noncomputable def localResidues (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  if p ∈ G.selected then {negativeResidue (G.localModulus S p) (G.owner p)}
  else G.shifts.image (negativeResidue p)

def localMultiplicity (p : ℕ) : ℕ := if p ∈ G.selected then 1 else G.shifts.card

theorem localModulus_pos (S : Finset ℕ) {p : ℕ} (hp : p ∈ G.primes) :
    0 < G.localModulus S p := pow_pos (G.prime p hp).pos _

theorem localModulus_eq_sq {S : Finset ℕ} {p : ℕ}
    (hp : p ∈ G.selected) (hS : p ∈ S) : G.localModulus S p = p ^ 2 := by
  simp only [localModulus, localExponent, if_pos hp, if_pos hS]

theorem localModulus_eq_prime_left {S : Finset ℕ} {p : ℕ}
    (hp : p ∈ G.selected) (hS : p ∉ S) : G.localModulus S p = p := by
  simp only [localModulus, localExponent, if_pos hp, if_neg hS, add_zero, pow_one]

theorem localModulus_eq_prime_right {S : Finset ℕ} {p : ℕ}
    (hp : p ∉ G.selected) (hS : p ∈ S) : G.localModulus S p = p := by
  simp only [localModulus, localExponent, if_neg hp, if_pos hS, zero_add, pow_one]

theorem localResidues_subset (S : Finset ℕ) (hS : S ⊆ G.primes) {p : ℕ}
    (hp : p ∈ G.selected ∪ S) : G.localResidues S p ⊆ range (G.localModulus S p) := by
  have hpP : p ∈ G.primes := (union_subset G.selected_subset hS) hp
  unfold localResidues
  split_ifs with hd
  · exact singleton_subset_iff.mpr (mem_range.mpr
      (negativeResidue_lt (G.localModulus_pos S hpP) (G.owner p)))
  · have hSp : p ∈ S := (mem_union.mp hp).resolve_left hd
    rw [G.localModulus_eq_prime_right hd hSp]
    intro x hx
    obtain ⟨j, _hj, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (negativeResidue_lt (G.prime p hpP).pos j)

theorem card_localResidues (S : Finset ℕ) {p : ℕ} (hp : p ∈ G.primes) :
    (G.localResidues S p).card = G.localMultiplicity p := by
  unfold localResidues localMultiplicity
  split_ifs with hd
  · exact card_singleton _
  · apply card_image_of_injOn
    intro i hi j hj hij
    exact negativeResidue_injective_on_range (G.prime p hp).pos
      (mem_range.mpr (G.shift_lt i hi p hp)) (mem_range.mpr (G.shift_lt j hj p hp)) hij

theorem local_condition_iff (S : Finset ℕ) (hS : S ⊆ G.primes) (n p : ℕ)
    (hp : p ∈ G.selected ∪ S) :
    n % G.localModulus S p ∈ G.localResidues S p ↔
      (p ∈ G.selected → p ∣ n + G.owner p) ∧ (p ∈ S → G.badPrime n p) := by
  have hpP := (union_subset G.selected_subset hS) hp
  have hp0 := (G.prime p hpP).pos
  by_cases hd : p ∈ G.selected
  · by_cases hSp : p ∈ S
    · rw [G.localModulus_eq_sq hd hSp]
      simp only [localResidues, G.localModulus_eq_sq hd hSp, mem_singleton,
        badPrime, hd, hSp, if_true, true_implies]
      rw [← dvd_add_iff_mod_eq_negativeResidue (pow_pos hp0 2)]
      exact ⟨fun h => ⟨(dvd_pow_self p (by decide : 2 ≠ 0)).trans h, h⟩, fun h => h.2⟩
    · rw [G.localModulus_eq_prime_left hd hSp]
      simp only [localResidues, G.localModulus_eq_prime_left hd hSp, mem_singleton,
        hd, hSp, if_true, false_implies, and_true, true_implies]
      exact (dvd_add_iff_mod_eq_negativeResidue hp0 n (G.owner p)).symm
  · have hSp : p ∈ S := (mem_union.mp hp).resolve_left hd
    rw [G.localModulus_eq_prime_right hd hSp]
    simp only [localResidues, badPrime, hd, hSp, if_false, false_implies, true_implies, true_and,
      mem_image]
    constructor
    · rintro ⟨j, hj, he⟩
      exact ⟨j, hj, (dvd_add_iff_mod_eq_negativeResidue hp0 n j).mpr he.symm⟩
    · rintro ⟨j, hj, he⟩
      exact ⟨j, hj, ((dvd_add_iff_mod_eq_negativeResidue hp0 n j).mp he).symm⟩

end PrimePatternGeometry
end LambertDigits.Digits.Foundation.Resonant
