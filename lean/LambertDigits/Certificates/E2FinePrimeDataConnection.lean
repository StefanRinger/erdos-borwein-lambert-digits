import LambertDigits.Certificates.E2LargePrimeStart
import LambertDigits.Certificates.PrimeListsBlock
import Mathlib.Data.Nat.Prime.Factorial

/-! Connect finite inverse-witness blocks to the precise large-prime family and
its two-coefficient starting vector. No generated data module is imported here. -/

open Finset

namespace LambertDigits.Certificates

/-- The interval 2049,...,4000000 is certified by the same inverse witnesses that
provide its prime list and additive numerical sums. -/
theorem e2FineLargePrimes_spec (factorial : ℕ) (hfact : factorial = Nat.factorial 2048)
    (witnesses : List ℕ) (hlen : witnesses.length = 3997952)
    (hvalid : primeInverseBlockValid factorial 2049 witnesses = true) :
    (primeInverseBlockPrimes 2049 witnesses).Nodup ∧
    (∀ p ∈ primeInverseBlockPrimes 2049 witnesses, 0 < p) ∧
    (primeInverseBlockPrimes 2049 witnesses).toFinset =
      (Nat.primesLE 4000000 \ Nat.primesLE 2048) := by
  have hcover : ∀ p : ℕ, p.Prime → p ≤ 2048 → p ∣ factorial := by
    intro p hp hpk
    rw [hfact]
    exact Nat.dvd_factorial hp.pos hpk
  have hsqrt : ∀ n ∈ Ico 2049 (2049 + witnesses.length), n.sqrt ≤ 2048 := by
    intro n hn
    have hn' := (mem_Ico.mp hn).2
    rw [hlen] at hn'
    have hsq : n < (2048 + 1)^2 := by norm_num; omega
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hsq)
  have hmem (n : ℕ) := mem_primeInverseBlockPrimes_iff factorial 2049 2048
    witnesses hcover hsqrt hvalid n
  refine ⟨primeInverseBlockPrimes_nodup 2049 witnesses, ?_, ?_⟩
  · intro p hp
    exact ((hmem p).mp hp).2.2.pos
  · ext p
    rw [List.mem_toFinset, hmem, mem_sdiff]
    constructor
    · rintro ⟨hlo, hhi, hprime⟩
      refine ⟨Nat.mem_primesLE.mpr ⟨?_, hprime⟩, ?_⟩
      · rw [hlen] at hhi
        omega
      · intro hpK
        have hpK' := Nat.le_of_mem_primesLE hpK
        omega
    · rintro ⟨hpN, hpK⟩
      have hprime := Nat.prime_of_mem_primesLE hpN
      have hpN' := Nat.le_of_mem_primesLE hpN
      have hlo : 2049 ≤ p := by
        by_contra h
        exact hpK (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩)
      refine ⟨hlo, ?_, hprime⟩
      rw [hlen]
      omega

/-- The two kernel-checked natural sums determine a starting lower vector for
exactly the primes between 2048 and four million. -/
theorem e2FineLargeStartLift_le (D C A B factorial : ℕ) (hD : 0 < D) (hAD : A ≤ D)
    (hfact : factorial = Nat.factorial 2048) (witnesses : List ℕ)
    (hlen : witnesses.length = 3997952)
    (hvalid : primeInverseBlockValid factorial 2049 witnesses = true)
    (hA : e2LargePrimeSquareGridSum D (primeInverseBlockPrimes 2049 witnesses) = A)
    (hB : e2LargePrimeThirdGridSum D (primeInverseBlockPrimes 2049 witnesses) = B)
    (u : Fin (C + 1)) :
    e2GridWeight D C (e2LargePrimeLift C (e2LargePrimeStart D A B)) u ≤
      e2LowerMarkMass (Nat.primesLE 4000000 \ Nat.primesLE 2048) 64 u.val := by
  obtain ⟨hnd, hpos, hset⟩ := e2FineLargePrimes_spec factorial hfact witnesses hlen hvalid
  have hcap : e2LargePrimeSquareGridSum D (primeInverseBlockPrimes 2049 witnesses) ≤ D := by
    rw [hA]
    exact hAD
  have h := e2LargePrimeStartLift_from_grid_sums D C hD
    (primeInverseBlockPrimes 2049 witnesses) hnd hpos hcap u
  simpa only [hA, hB, hset] using h

/-- The small and large certified prime families cover the entire cutoff. -/
theorem e2FinePrimeFamily_union :
    Nat.primesLE 2048 ∪ (Nat.primesLE 4000000 \ Nat.primesLE 2048) =
      Nat.primesLE 4000000 := by
  apply union_sdiff_of_subset
  intro p hp
  exact Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primesLE hp).trans (by decide), Nat.prime_of_mem_primesLE hp⟩

/-- After the small-prime updates, the same initial lower vector lies below the
full finite CRT histogram, for any bounded valuation-cutoff function. -/
theorem e2FineSmallFold_lower (D C : ℕ) (hD : 0 < D) (cap : ℕ → ℕ)
    (small : List ℕ) (hnd : small.Nodup) (hset : small.toFinset = Nat.primesLE 2048)
    (hcap : ∀ p ∈ small, cap p ≤ 64) (initial : Fin (C + 1) → ℕ)
    (hinit : ∀ u, e2GridWeight D C initial u ≤
      e2LowerMarkMass (Nat.primesLE 4000000 \ Nat.primesLE 2048) 64 u.val)
    (u : Fin (C + 1)) :
    e2GridWeight D C (e2PrimeGridFoldFrom D C cap small initial) u ≤
      e2LowerMarkMass (Nat.primesLE 4000000) 64 u.val := by
  have hpos : ∀ p ∈ small, 0 < p := by
    intro p hp
    have hp' : p ∈ Nat.primesLE 2048 := by rw [← hset]; exact List.mem_toFinset.mpr hp
    exact (Nat.prime_of_mem_primesLE hp').pos
  have hdis : ∀ p ∈ small, p ∉ (Nat.primesLE 4000000 \ Nat.primesLE 2048) := by
    intro p hp hp'
    have hpK : p ∈ Nat.primesLE 2048 := by rw [← hset]; exact List.mem_toFinset.mpr hp
    exact (mem_sdiff.mp hp').2 hpK
  have h := e2PrimeGridFoldFrom_le D C hD cap
    (Nat.primesLE 4000000 \ Nat.primesLE 2048) initial hinit small hnd hpos hcap hdis u
  simpa only [hset, e2FinePrimeFamily_union] using h

#print axioms e2FineLargePrimes_spec
#print axioms e2FineLargeStartLift_le
#print axioms e2FineSmallFold_lower

end LambertDigits.Certificates
