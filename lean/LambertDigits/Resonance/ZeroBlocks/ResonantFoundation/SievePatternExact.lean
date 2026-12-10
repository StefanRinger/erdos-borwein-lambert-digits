import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternLocal

/-! # The selected-prime sieve predicate is exactly the original exactCore event -/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem equal_shifts_of_common_divisor {p n i j : ℕ} (hi : i < p) (hj : j < p)
    (hdi : p ∣ n + i) (hdj : p ∣ n + j) : i = j := by
  have h := (Nat.modEq_zero_iff_dvd.mpr hdi).trans (Nat.modEq_zero_iff_dvd.mpr hdj).symm
  exact (Nat.ModEq.add_left_cancel' n h).eq_of_lt_of_lt hi hj

namespace PrimePatternGeometry

variable (G : PrimePatternGeometry)

noncomputable def assignedCore (j : ℕ) : Finset ℕ :=
  G.selected.filter (fun p => G.owner p = j)

theorem exactPattern_iff_exactCore (n : ℕ) :
    G.exactPattern n ↔ Nat.ModEq G.modulus n G.residue ∧
      ∀ j ∈ G.shifts, exactCore G.primes (n + j) = some (G.assignedCore j) := by
  constructor
  · rintro ⟨hb, hbad⟩
    have hnot (p : ℕ) (hp : p ∈ G.primes) : ¬G.badPrime n p := by
      intro h
      have hh : p ∈ G.badPrimes n := mem_filter.mpr ⟨hp, h⟩
      rw [hbad] at hh
      exact notMem_empty p hh
    refine ⟨hb.1, ?_⟩
    intro j hj
    apply (exactCore_eq_some_iff G.primes (G.assignedCore j) (n + j)).mpr
    constructor
    · intro p hp hsq
      have hdiv : p ∣ n + j := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
      by_cases hd : p ∈ G.selected
      · have heq : G.owner p = j := equal_shifts_of_common_divisor
          (G.shift_lt _ (G.owner_mem p hd) p hp) (G.shift_lt j hj p hp) (hb.2 p hd) hdiv
        apply hnot p hp
        simpa only [badPrime, if_pos hd, heq] using hsq
      · apply hnot p hp
        simp only [badPrime, if_neg hd]
        exact ⟨j, hj, hdiv⟩
    · ext p
      constructor
      · intro hp
        obtain ⟨hpP, hdiv⟩ := mem_filter.mp hp
        have hd : p ∈ G.selected := by
          by_contra hnd
          apply hnot p hpP
          simp only [badPrime, if_neg hnd]
          exact ⟨j, hj, hdiv⟩
        have heq := equal_shifts_of_common_divisor
          (G.shift_lt _ (G.owner_mem p hd) p hpP) (G.shift_lt j hj p hpP) (hb.2 p hd) hdiv
        exact mem_filter.mpr ⟨hd, heq⟩
      · intro hp
        obtain ⟨hd, heq⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨G.selected_subset hd, heq ▸ hb.2 p hd⟩
  · rintro ⟨hQ, hcores⟩
    have hdiv (p : ℕ) (hp : p ∈ G.selected) : p ∣ n + G.owner p := by
      apply exactCore_some_dvd (hcores (G.owner p) (G.owner_mem p hp))
      exact mem_filter.mpr ⟨hp, rfl⟩
    refine ⟨⟨hQ, hdiv⟩, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpP, hbad⟩ := mem_filter.mp hp
    by_cases hd : p ∈ G.selected
    · have hsq : p ^ 2 ∣ n + G.owner p := by simpa only [badPrime, if_pos hd] using hbad
      exact exactCore_some_not_square (hcores (G.owner p) (G.owner_mem p hd)) hpP hsq
    · obtain ⟨j, hj, hhit⟩ := (show ∃ j ∈ G.shifts, p ∣ n + j by
        simpa only [badPrime, if_neg hd] using hbad)
      have heq := ((exactCore_eq_some_iff _ _ _).mp (hcores j hj)).2
      have hmem : p ∈ G.assignedCore j := by rw [← heq]; exact mem_filter.mpr ⟨hpP, hhit⟩
      exact hd (mem_filter.mp hmem).1

noncomputable def siftedCount (N : ℕ) : ℕ :=
  ((Ioc N (2 * N)).filter G.exactPattern).card

theorem siftedCount_eq_exactPatternCount (N : ℕ) :
    G.siftedCount N = exactPatternCount N G.modulus G.residue G.primes G.shifts
      (fun j => G.assignedCore j) := by
  unfold siftedCount exactPatternCount apClass
  congr 1
  ext n
  simp only [mem_filter, G.exactPattern_iff_exactCore]
  constructor
  · rintro ⟨hn, hQ, hc⟩
    exact ⟨⟨hn, hQ⟩, fun j => hc j j.property⟩
  · rintro ⟨⟨hn, hQ⟩, hc⟩
    exact ⟨hn, hQ, fun j hj => hc ⟨j, hj⟩⟩

end PrimePatternGeometry
end LambertDigits.Digits.Foundation.Resonant
