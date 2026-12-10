import LambertDigits.Certificates.PrimeLists

/-! Linear extraction of a prime list from modular inverse and proper-divisor
witnesses. Closed certificates compare ordinary lists, without evaluating
`Nat.Prime` or deduplicating a large finite set. -/

open Finset

namespace LambertDigits.Certificates

/-- Increasing prime indices selected by a certified witness block. -/
def primeInverseBlockPrimes (offset : ℕ) (witnesses : List ℕ) : List ℕ :=
  ((witnesses.zipIdx offset).filter (fun z => decide (z.2 ≤ z.1))).map Prod.snd

/-- The block has distinct indices independently of its witness values. -/
theorem primeInverseBlockPrimes_nodup (offset : ℕ) (witnesses : List ℕ) :
    (primeInverseBlockPrimes offset witnesses).Nodup := by
  have hsub : List.Sublist (primeInverseBlockPrimes offset witnesses)
      ((witnesses.zipIdx offset).map Prod.snd) :=
    List.Sublist.map _ List.filter_sublist
  have hnodup : ((witnesses.zipIdx offset).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  exact hnodup.sublist hsub

/-- Membership in the extracted block is exactly primality within its index interval. -/
theorem mem_primeInverseBlockPrimes_iff (A offset k : ℕ) (witnesses : List ℕ)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A)
    (hsqrt : ∀ n ∈ Ico offset (offset + witnesses.length), n.sqrt ≤ k)
    (hvalid : primeInverseBlockValid A offset witnesses = true) (n : ℕ) :
    n ∈ primeInverseBlockPrimes offset witnesses ↔
      offset ≤ n ∧ n < offset + witnesses.length ∧ n.Prime := by
  constructor
  · intro hn
    obtain ⟨⟨w, m⟩, hwm, hmn⟩ := List.mem_map.mp hn
    obtain ⟨hmem, hw⟩ := List.mem_filter.mp hwm
    change m = n at hmn
    subst m
    have hlo : offset ≤ n := List.le_snd_of_mem_zipIdx hmem
    have hhi : n < offset + witnesses.length := List.snd_lt_add_of_mem_zipIdx hmem
    have hw' : n ≤ w := by simpa using hw
    exact ⟨hlo, hhi, (primeInverseBlockValid_sound A offset k witnesses hcover hvalid
      hmem (hsqrt n (mem_Ico.mpr ⟨hlo, hhi⟩))).mpr hw'⟩
  · rintro ⟨hlo, hhi, hprime⟩
    have hmapped : n ∈ (witnesses.zipIdx offset).map Prod.snd := by
      rw [List.zipIdx_map_snd]
      exact List.mem_range'_1.mpr ⟨hlo, hhi⟩
    obtain ⟨⟨w, m⟩, hmem, hmn⟩ := List.mem_map.mp hmapped
    change m = n at hmn
    subst m
    have hw : n ≤ w := (primeInverseBlockValid_sound A offset k witnesses hcover hvalid
      hmem (hsqrt n (mem_Ico.mpr ⟨hlo, hhi⟩))).mp hprime
    apply List.mem_map.mpr
    refine ⟨(w, n), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl⟩
    simpa using hw

/-- A short initial prime list and one certified consecutive block identify an
arbitrary literal decreasing list using only a linear list-equality certificate. -/
theorem primeList_of_inverseBlock (A offset k N : ℕ)
    (witnesses small L : List ℕ)
    (hoffset : 0 < offset) (hlen : offset + witnesses.length = N + 1)
    (hsmall : small.toFinset = (offset - 1).primesLE)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ A)
    (hsqrt : ∀ n ∈ Ico offset (offset + witnesses.length), n.sqrt ≤ k)
    (hvalid : primeInverseBlockValid A offset witnesses = true)
    (hlist : L = (small ++ primeInverseBlockPrimes offset witnesses).reverse) :
    L.toFinset = N.primesLE := by
  ext n
  have hsm : n ∈ small ↔ n < offset ∧ n.Prime := by
    rw [← List.mem_toFinset, hsmall, Nat.mem_primesLE]
    constructor
    · rintro ⟨hn, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hn, hp⟩
      exact ⟨by omega, hp⟩
  have hb := mem_primeInverseBlockPrimes_iff A offset k witnesses hcover hsqrt hvalid n
  rw [List.mem_toFinset, hlist, List.mem_reverse, List.mem_append, hsm, hb, Nat.mem_primesLE]
  constructor
  · rintro (⟨hn, hp⟩ | ⟨hlo, hhi, hp⟩)
    · exact ⟨by omega, hp⟩
    · exact ⟨by omega, hp⟩
  · rintro ⟨hn, hp⟩
    by_cases hlo : n < offset
    · exact Or.inl ⟨hlo, hp⟩
    · exact Or.inr ⟨by omega, by omega, hp⟩

/-- Consecutive independently checked blocks concatenate without rechecking
any of their arithmetic witnesses. -/
theorem primeInverseBlockValid_append (A offset : ℕ) (xs ys : List ℕ)
    (hx : primeInverseBlockValid A offset xs = true)
    (hy : primeInverseBlockValid A (offset + xs.length) ys = true) :
    primeInverseBlockValid A offset (xs ++ ys) = true := by
  simpa only [primeInverseBlockValid, List.zipIdx_append, List.all_append,
    Bool.and_eq_true] using And.intro hx hy

/-- Extraction of prime indices commutes with concatenating consecutive blocks. -/
theorem primeInverseBlockPrimes_append (offset : ℕ) (xs ys : List ℕ) :
    primeInverseBlockPrimes offset (xs ++ ys) =
      primeInverseBlockPrimes offset xs ++
        primeInverseBlockPrimes (offset + xs.length) ys := by
  simp only [primeInverseBlockPrimes, List.zipIdx_append, List.filter_append, List.map_append]

#print axioms primeInverseBlockPrimes_nodup
#print axioms primeList_of_inverseBlock

end LambertDigits.Certificates
