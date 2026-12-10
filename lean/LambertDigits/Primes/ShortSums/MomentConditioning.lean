import LambertDigits.Primes.ShortSums.FiniteEnergy
import LambertDigits.Primes.ShortSums.PrimeConditioning
import LambertDigits.Primes.ShortSums.MomentExpansion

/-!
# Finite conditioning on the first coordinates

A good prime is chosen for each tuple, and a finite Cauchy inequality
then makes the choice uniform. The singular branch remains visible
until the separate Hölder step.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

/-- The first `k` coordinates of a `b`-tuple, with values `1,...,N`. -/
def firstCoordinates {k b N : ℕ} (hkb : k ≤ b) (x : Fin b → Fin N) : Fin k → ℤ :=
  fun i => (((x (Fin.castLE hkb i)).val + 1 : ℕ) : ℤ)

def goodTuple (k b N : ℕ) (hkb : k ≤ b) : Finset (Fin b → Fin N) :=
  Finset.univ.filter fun x => Function.Injective (firstCoordinates hkb x)

def singularTuple (k b N : ℕ) (hkb : k ≤ b) : Finset (Fin b → Fin N) :=
  Finset.univ.filter fun x => ¬Function.Injective (firstCoordinates hkb x)

def modulusGoodTuple (p k b N : ℕ) (hkb : k ≤ b) : Finset (Fin b → Fin N) :=
  Finset.univ.filter fun x =>
    Function.Injective (fun i => (firstCoordinates hkb x i : ZMod p))

/-- Energy of a restricted set of Vinogradov tuples. -/
def momentEnergy (k b N : ℕ) (S : Finset (Fin b → Fin N)) : ℕ :=
  fiberEnergy (tupleFrequency (powerFrequency k N)) S

theorem moment_energy_univ (k b N : ℕ) :
    momentEnergy k b N Finset.univ = vinogradovCount b k N := by
  rw [← frequency_energy_power_eq]
  unfold momentEnergy fiberEnergy frequencyEnergy
  congr 1
  ext xy
  simp

theorem first_coordinates_diff_le {k b N : ℕ} (hkb : k ≤ b) (x : Fin b → Fin N)
    (i j : Fin k) :
    (firstCoordinates hkb x i - firstCoordinates hkb x j).natAbs ≤ N := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  apply abs_sub_le_of_nonneg_of_le
  · exact Int.natCast_nonneg _
  · change (((x (Fin.castLE hkb i)).val + 1 : ℕ) : ℤ) ≤ N
    exact_mod_cast Nat.succ_le_of_lt (x (Fin.castLE hkb i)).isLt
  · exact Int.natCast_nonneg _
  · change (((x (Fin.castLE hkb j)).val + 1 : ℕ) : ℤ) ≤ N
    exact_mod_cast Nat.succ_le_of_lt (x (Fin.castLE hkb j)).isLt

/-- All good tuples are covered by the nonsingular residue-class
sets of the fixed prime family. -/
theorem good_tuple_prime_cover {k b N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hkb : k ≤ b) (P : Finset ℕ) (hcard : P.card = k ^ 3)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, N < p ^ k) :
    ∀ x ∈ goodTuple k b N hkb, ∃ p ∈ P, x ∈ modulusGoodTuple p k b N hkb := by
  intro x hx
  have hxinj := (Finset.mem_filter.mp hx).2
  obtain ⟨p, hp, hpinj⟩ := exists_nonsingular_prime_in_family hk hN
    (firstCoordinates hkb x) hxinj (first_coordinates_diff_le hkb x) P hcard hprime hlarge
  exact ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpinj⟩⟩

/-- A single prime in the family controls the energy of the good
part with the uniform factor `k^6`. -/
theorem exists_prime_goodMomentEnergy_bound {k b N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hkb : k ≤ b) (P : Finset ℕ) (hcard : P.card = k ^ 3)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, N < p ^ k) :
    ∃ p ∈ P, momentEnergy k b N (goodTuple k b N hkb) ≤
      k ^ 6 * momentEnergy k b N (modulusGoodTuple p k b N hkb) := by
  have hP : P.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨p, hp, hbound⟩ := exists_fiber_energy_cover_bound
    (tupleFrequency (powerFrequency k N)) (goodTuple k b N hkb) P hP
    (fun p => modulusGoodTuple p k b N hkb) (good_tuple_prime_cover hk hN hkb P hcard hprime hlarge)
  refine ⟨p, hp, ?_⟩
  simpa only [momentEnergy, hcard, ← pow_mul] using hbound

set_option maxHeartbeats 600000 in
/-- Precise finite dichotomy before analytic collision Hölder:
either the singular part dominates or a good prime from the family does. -/
theorem moment_conditioning_dichotomy {k b N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hkb : k ≤ b) (P : Finset ℕ) (hcard : P.card = k ^ 3)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, N < p ^ k) :
    vinogradovCount b k N ≤ 4 * momentEnergy k b N (singularTuple k b N hkb) ∨
      ∃ p ∈ P, vinogradovCount b k N ≤
        4 * k ^ 6 * momentEnergy k b N (modulusGoodTuple p k b N hkb) := by
  have hsplit : momentEnergy k b N Finset.univ ≤
    2 * (momentEnergy k b N (goodTuple k b N hkb) +
      momentEnergy k b N (singularTuple k b N hkb)) := by
    convert fiber_energy_split_le
      (tupleFrequency (powerFrequency k N)) (Finset.univ : Finset (Fin b → Fin N))
      (fun x => Function.Injective (firstCoordinates hkb x)) using 1
    dsimp only [momentEnergy]
    congr 2 <;> congr 1 <;> ext x <;> simp [goodTuple, singularTuple]
  rw [moment_energy_univ] at hsplit
  by_cases hsing : momentEnergy k b N (goodTuple k b N hkb) ≤
      momentEnergy k b N (singularTuple k b N hkb)
  · exact Or.inl (by omega)
  · obtain ⟨p, hp, hbound⟩ :=
      exists_prime_goodMomentEnergy_bound hk hN hkb P hcard hprime hlarge
    have hJ : vinogradovCount b k N ≤ 4 * momentEnergy k b N (goodTuple k b N hkb) := by
      omega
    refine Or.inr ⟨p, hp, ?_⟩
    simpa only [mul_assoc] using hJ.trans (Nat.mul_le_mul_left 4 hbound)

end LambertDigits.Primes.ShortSums
