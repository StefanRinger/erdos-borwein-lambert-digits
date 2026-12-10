import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SieveTupleGeometry

/-!
# The extra-prime event is a genuine CRT refinement of the base progression

The additional prime is outside the middle window and coprime to the
original modulus. It contributes exactly one factor 1/p to the main mass;
the finite sieve densities and the CRT error multiplicities are unchanged.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry

variable (G : PrimePatternGeometry)

noncomputable def markedGeometry (p i : ℕ) (hp : Nat.Prime p) (hpP : p ∉ G.primes)
    (hQp : Nat.Coprime G.modulus p) : PrimePatternGeometry where
  modulus := G.modulus * p
  residue := Nat.chineseRemainder hQp G.residue (negativeResidue p i)
  shifts := G.shifts
  primes := G.primes
  selected := G.selected
  owner := G.owner
  modulus_pos := Nat.mul_pos G.modulus_pos hp.pos
  prime := G.prime
  selected_subset := G.selected_subset
  owner_mem := G.owner_mem
  shift_lt := G.shift_lt
  coprime := by
    intro q hq
    apply Nat.coprime_mul_iff_left.mpr
    exact ⟨G.coprime q hq, (Nat.coprime_primes hp (G.prime q hq)).mpr
      (fun he => hpP (he ▸ hq))⟩

theorem marked_modEq_iff (p i : ℕ) (hp : Nat.Prime p) (hpP : p ∉ G.primes)
    (hQp : Nat.Coprime G.modulus p) (n : ℕ) :
    Nat.ModEq (G.markedGeometry p i hp hpP hQp).modulus n
      (G.markedGeometry p i hp hpP hQp).residue ↔
        Nat.ModEq G.modulus n G.residue ∧ p ∣ n + i := by
  let b := Nat.chineseRemainder hQp G.residue (negativeResidue p i)
  constructor
  · intro h
    have h' : Nat.ModEq (G.modulus * p) n b := h
    have hQ := (h'.of_mul_right p).trans b.property.1
    have hpmod := (h'.of_mul_left G.modulus).trans b.property.2
    have hpeq : n % p = negativeResidue p i :=
      hpmod.trans (Nat.mod_eq_of_lt (negativeResidue_lt hp.pos i))
    exact ⟨hQ, (dvd_add_iff_mod_eq_negativeResidue hp.pos n i).mpr hpeq⟩
  · rintro ⟨hQ, hdiv⟩
    have hpeq := (dvd_add_iff_mod_eq_negativeResidue hp.pos n i).mp hdiv
    have hpmod : Nat.ModEq p n (negativeResidue p i) := by
      change n % p = negativeResidue p i % p
      rwa [Nat.mod_eq_of_lt (negativeResidue_lt hp.pos i)]
    exact Nat.chineseRemainder_modEq_unique hQp hQ hpmod

theorem marked_siftedCount_eq_extraPatternCount (N p i : ℕ) (hp : Nat.Prime p)
    (hpP : p ∉ G.primes) (hQp : Nat.Coprime G.modulus p) :
    (G.markedGeometry p i hp hpP hQp).siftedCount N =
      extraPatternCount N G.modulus G.residue G.primes G.shifts
        (fun j => G.assignedCore j) i p := by
  unfold siftedCount extraPatternCount apClass
  congr 1
  ext n
  simp only [mem_filter, (G.markedGeometry p i hp hpP hQp).exactPattern_iff_exactCore,
    G.marked_modEq_iff p i hp hpP hQp n]
  constructor
  · rintro ⟨hn, ⟨hQ, hpdiv⟩, hcores⟩
    exact ⟨⟨hn, hQ⟩, ⟨fun j => hcores j j.property, hpdiv⟩⟩
  · rintro ⟨⟨hn, hQ⟩, ⟨hcores, hpdiv⟩⟩
    exact ⟨hn, ⟨hQ, hpdiv⟩, fun j hj => hcores ⟨j, hj⟩⟩

end LambertDigits.Digits.Foundation.Resonant.PrimePatternGeometry
