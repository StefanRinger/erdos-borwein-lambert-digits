import LambertDigits.Applications.Classical.IdealsPrimeWeights
import LambertDigits.Applications.Classical.WeightedVectors

/-!
# Actual prime-power norm fibers as weighted exponent vectors

The map takes the multiplicities in the unique prime-ideal factorization.
Its inverse forms the actual product of prime-ideal powers. Neither a
counting formula nor class membership is assumed.
-/

noncomputable section
open Finset UniqueFactorizationMonoid
open scoped BigOperators NumberField Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

def primeIdealProduct (p : ℕ) (e : IdealPrimesAbove K p → ℕ) : Ideal (𝓞 K) :=
  ∏ P : IdealPrimesAbove K p, P.1 ^ e P

theorem primeIdealProduct_absNorm (p : ℕ) (e : IdealPrimesAbove K p → ℕ) :
    (primeIdealProduct K p e).absNorm =
      p ^ (∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P * e P) := by
  unfold primeIdealProduct
  rw [map_prod]
  simp_rw [map_pow, idealPrimeNorm_eq K p, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]

theorem primeIdealProduct_ne_bot {p : ℕ} (hp : p.Prime) (e : IdealPrimesAbove K p → ℕ) :
    primeIdealProduct K p e ≠ ⊥ := by
  intro hz
  have hh := primeIdealProduct_absNorm K p e
  rw [hz, Ideal.absNorm_bot] at hh
  exact (pow_ne_zero _ hp.ne_zero) hh.symm

private theorem primeIdeal_prime {p : ℕ} (hp : p.Prime) (P : IdealPrimesAbove K p) :
    Prime P.1 := (Ideal.prime_iff_isPrime (idealPrime_ne_bot K hp P)).mpr inferInstance

/-- Every named prime has exactly its prescribed multiplicity in the actual product. -/
theorem primeIdealProduct_count {p : ℕ} (hp : p.Prime)
    (e : IdealPrimesAbove K p → ℕ) (P : IdealPrimesAbove K p) :
    (normalizedFactors (primeIdealProduct K p e)).count P.1 = e P := by
  have hgeneral (s : Finset (IdealPrimesAbove K p)) :
      (normalizedFactors (∏ Q ∈ s, Q.1 ^ e Q)).count P.1 =
        ∑ Q ∈ s, if Q = P then e Q else 0 := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, normalizedFactors_one,
          Multiset.count_zero]
    | @insert Q s hQ ih =>
        rw [Finset.prod_insert hQ, normalizedFactors_mul
          (pow_ne_zero _ (primeIdeal_prime K hp Q).ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun R _hR =>
            pow_ne_zero _ (primeIdeal_prime K hp R).ne_zero),
          Multiset.count_add, (primeIdeal_prime K hp Q).irreducible.normalizedFactors_pow,
          normalize_eq, Multiset.count_replicate, ih, Finset.sum_insert hQ]
        simp only [Subtype.val_inj]
  simpa [primeIdealProduct] using hgeneral Finset.univ

/-- A prime divisor of an ideal of norm `p^v` is an actual prime above `p`. -/
theorem normFiber_factor_mem_primesAbove {p v : ℕ} (hp : p.Prime)
    (I : IdealNormFiber K (p ^ v)) {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ normalizedFactors I.1.1) :
    Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  have hh := (Ideal.mem_normalizedFactors_iff I.1.2).mp hQ
  have hmem : (p : 𝓞 K) ^ v ∈ Q := by
    rw [← Nat.cast_pow, ← I.2]
    exact hh.2 (Ideal.absNorm_mem I.1.1)
  refine ⟨hh.1, ?_⟩
  apply (Ideal.liesOver_span_iff hh.1.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
  simpa only [map_natCast] using hh.1.mem_of_pow_mem v hmem

/-- Reconstruct the actual ideal from the counts of its prime factors over `p`. -/
theorem primeIdealProduct_counts {p v : ℕ} (hp : p.Prime)
    (I : IdealNormFiber K (p ^ v)) :
    primeIdealProduct K p (fun P => (normalizedFactors I.1.1).count P.1) = I.1.1 := by
  have hs : (normalizedFactors I.1.1).toFinset ⊆
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset := by
    intro Q hQ
    exact Set.mem_toFinset.mpr
      (normFiber_factor_mem_primesAbove K hp I (Multiset.mem_toFinset.mp hQ))
  calc
    primeIdealProduct K p (fun P => (normalizedFactors I.1.1).count P.1) =
        ∏ Q ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
          Q ^ (normalizedFactors I.1.1).count Q := by
      exact Finset.prod_set_coe
        (f := fun Q : Ideal (𝓞 K) => Q ^ (normalizedFactors I.1.1).count Q) _
    _ = (normalizedFactors I.1.1).prod :=
      (Finset.prod_multiset_count_of_subset _ _ hs).symm
    _ = I.1.1 := Ideal.prod_normalizedFactors_eq_self I.1.2

theorem normFiber_weighted_sum_counts {p v : ℕ} (hp : p.Prime)
    (I : IdealNormFiber K (p ^ v)) :
    (∑ P : IdealPrimesAbove K p,
      idealPrimeWeight K p P * (normalizedFactors I.1.1).count P.1) = v := by
  have hh := primeIdealProduct_absNorm K p (fun P => (normalizedFactors I.1.1).count P.1)
  rw [primeIdealProduct_counts K hp I, I.2] at hh
  exact Nat.pow_right_injective hp.two_le hh.symm

abbrev IdealPrimeExponentFiber (p v : ℕ) :=
  {e : IdealPrimesAbove K p → ℕ //
    (∑ P : IdealPrimesAbove K p, idealPrimeWeight K p P * e P) = v}

/-- Actual unique factorization identifies the norm fiber with prime-ideal exponents. -/
def idealNormFiber_primeExponent_equiv {p : ℕ} (hp : p.Prime) (v : ℕ) :
    IdealNormFiber K (p ^ v) ≃ IdealPrimeExponentFiber K p v where
  toFun I := ⟨fun P => (normalizedFactors I.1.1).count P.1,
    normFiber_weighted_sum_counts K hp I⟩
  invFun e := ⟨⟨primeIdealProduct K p e.1, primeIdealProduct_ne_bot K hp e.1⟩,
    by rw [primeIdealProduct_absNorm, e.2]⟩
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    exact primeIdealProduct_counts K hp I
  right_inv e := by
    apply Subtype.ext
    funext P
    exact primeIdealProduct_count K hp e.1 P

/-- Reindex the genuine prime ideals by their finite enumeration. -/
def primeExponent_weightedVector_equiv (p v : ℕ) :
    IdealPrimeExponentFiber K p v ≃ WeightedVectorsEQ (idealPrimeWeights K p) v where
  toFun e := ⟨fun i => e.1 (idealPrimeEnumeration K p i), by
    change (∑ i, idealPrimeWeight K p (idealPrimeEnumeration K p i) *
      e.1 (idealPrimeEnumeration K p i)) = v
    rw [(idealPrimeEnumeration K p).sum_comp
      (fun P => idealPrimeWeight K p P * e.1 P)]
    exact e.2⟩
  invFun e := ⟨fun P => e.1 ((idealPrimeEnumeration K p).symm P), by
    change (∑ P : IdealPrimesAbove K p,
      idealPrimeWeight K p P * e.1 ((idealPrimeEnumeration K p).symm P)) = v
    rw [← (idealPrimeEnumeration K p).sum_comp
      (fun P => idealPrimeWeight K p P * e.1 ((idealPrimeEnumeration K p).symm P))]
    simpa only [Equiv.symm_apply_apply, idealPrimeWeights] using e.2⟩
  left_inv e := by
    apply Subtype.ext
    funext P
    simp
  right_inv e := by
    apply Subtype.ext
    funext i
    simp

/-- The precise standard algebraic norm-fiber bridge, proved here without an assumption. -/
def idealNormFiber_prime_pow_equiv {p : ℕ} (hp : p.Prime) (v : ℕ) :
    IdealNormFiber K (p ^ v) ≃ WeightedVectorsEQ (idealPrimeWeights K p) v :=
  (idealNormFiber_primeExponent_equiv K hp v).trans (primeExponent_weightedVector_equiv K p v)

theorem idealNormCount_prime_pow_eq_weightedExactVectorCount {p : ℕ} (hp : p.Prime) (v : ℕ) :
    idealNormCount K (p ^ v) = weightedExactVectorCount (idealPrimeWeights K p) v :=
  Nat.card_congr (idealNormFiber_prime_pow_equiv K hp v)

theorem idealDivisorCount_prime_pow_eq_weightedVectorCount {p : ℕ} (hp : p.Prime) (v : ℕ) :
    idealDivisorCount K (p ^ v) = weightedVectorCount (idealPrimeWeights K p) v := by
  rw [idealDivisorCount_prime_pow K hp v]
  simp_rw [idealNormCount_prime_pow_eq_weightedExactVectorCount K hp]
  exact sum_weightedExactVectorCount _ (idealPrimeWeights_pos K p) v

#print axioms primeIdealProduct_count
#print axioms primeIdealProduct_counts
#print axioms idealNormFiber_prime_pow_equiv
#print axioms idealNormCount_prime_pow_eq_weightedExactVectorCount
#print axioms idealDivisorCount_prime_pow_eq_weightedVectorCount

end LambertDigits.Applications.Classical
