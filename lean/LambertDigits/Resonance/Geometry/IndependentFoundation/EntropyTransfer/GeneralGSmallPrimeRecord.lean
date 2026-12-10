import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.GeneralGCoefficientRecord

/-!
# The actual small-prime record under multiplication and exact division

The small-prime exponent vector is explicitly recorded with its fixed
prime identities. All remaining information consists of the two exponent
multisets from GeneralGCoefficientRecord. Multiplying by d, or dividing
exactly by d, changes only the small coordinates when every prime divisor
of d lies there. The selected large singleton exponents are never added
to this record.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Only the fixed small set retains prime identities. -/
structure GSmallPrimeRecord (small : Finset ι) where
  largeRecord : GCoefficientRecord
  smallExponents : ↥small → ℕ
  deriving DecidableEq

def generalGSmallPrimeRecord (P small inside : Finset ι) (v : ι → ℕ) :
    GSmallPrimeRecord small where
  largeRecord := generalGCoefficientRecord (P \ small) inside v
  smallExponents := fun p => v p

/-- The small-prime change is explicit and may depend on the named small
prime. The large correction still uses only actual exponent multisets. -/
def GSmallPrimeRecord.correction {small : Finset ι} (w : GSmallPrimeRecord small)
    (G : ℕ → ℝ) (a : ℝ) (smallChange : ↥small → ℕ → ℕ) : ℝ :=
  w.largeRecord.correction G a * ∏ p : small, G (smallChange p (w.smallExponents p))

theorem generalG_smallPrime_factorization
    (P small inside : Finset ι) (hsmallP : small ⊆ P) (v v' : ι → ℕ)
    (smallChange : ↥small → ℕ → ℕ)
    (hlarge : ∀ p ∈ P \ small, v' p = v p)
    (hsmall : ∀ p : small, v' p = smallChange p (v p))
    (G : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (hG0 : G 0 = 1) (hG1 : G 1 = a) :
    (∏ p ∈ P, G (v' p)) = a ^ insidePositiveCount (P \ small) inside v *
      (generalGSmallPrimeRecord P small inside v).correction G a smallChange := by
  rw [← prod_sdiff hsmallP]
  have hl : (∏ p ∈ P \ small, G (v' p)) = ∏ p ∈ P \ small, G (v p) :=
    prod_congr rfl fun p hp => by rw [hlarge p hp]
  rw [hl, generalG_coefficient_factorization (P \ small) inside v G a ha hG0 hG1]
  have hs : (∏ p ∈ small, G (v' p)) = ∏ p : small, G (smallChange p (v p)) := by
    rw [← prod_coe_sort small (fun p => G (v' p))]
    exact prod_congr rfl fun p _ => by rw [hsmall p]
  rw [hs]
  exact mul_assoc _ _ _

/-- Changing only selected zero/singleton exponents leaves both genuine
large-prime multisets unchanged. The positive count is allowed to change. -/
theorem generalGCoefficientRecord_eq_of_singleton_changes
    (P inside : Finset ι) (v v' : ι → ℕ)
    (hchange : ∀ p ∈ P, v p = v' p ∨ (p ∈ inside ∧ v p ≤ 1 ∧ v' p ≤ 1)) :
    generalGCoefficientRecord P inside v = generalGCoefficientRecord P inside v' := by
  have hout : P.filter (fun p => p ∉ inside ∧ 0 < v p) =
      P.filter (fun p => p ∉ inside ∧ 0 < v' p) := by
    apply filter_congr
    intro p hp
    rcases hchange p hp with he | h
    · rw [he]
    · simp only [h.1, not_true_eq_false, false_and]
  have hrep : P.filter (fun p => p ∈ inside ∧ 2 ≤ v p) =
      P.filter (fun p => p ∈ inside ∧ 2 ≤ v' p) := by
    apply filter_congr
    intro p hp
    rcases hchange p hp with he | h
    · rw [he]
    · have hv : ¬2 ≤ v p := by omega
      have hv' : ¬2 ≤ v' p := by omega
      simp only [hv, hv', and_false]
  unfold generalGCoefficientRecord
  congr 1
  · apply Multiset.map_congr (congrArg Finset.val hout)
    intro p hp
    have hp' := mem_filter.mp (show p ∈ P.filter (fun p => p ∉ inside ∧ 0 < v' p) from hp)
    rcases hchange p hp'.1 with he | h
    · exact he
    · exact False.elim (hp'.2.1 h.1)
  · apply Multiset.map_congr (congrArg Finset.val hrep)
    intro p hp
    have hp' := mem_filter.mp (show p ∈ P.filter (fun p => p ∈ inside ∧ 2 ≤ v' p) from hp)
    rcases hchange p hp'.1 with he | h
    · exact he
    · omega

/-- The full W record is invariant under every selected large singleton
change. In particular, a permutation of those singleton source labels
does not alter the recorded small exponents or either residual multiset. -/
theorem generalGSmallPrimeRecord_eq_of_singleton_changes
    (P small inside : Finset ι) (hsmallP : small ⊆ P) (v v' : ι → ℕ)
    (hchange : ∀ p ∈ P, v p = v' p ∨
      (p ∈ inside ∧ p ∉ small ∧ v p ≤ 1 ∧ v' p ≤ 1)) :
    generalGSmallPrimeRecord P small inside v = generalGSmallPrimeRecord P small inside v' := by
  have hl := generalGCoefficientRecord_eq_of_singleton_changes (P \ small) inside v v'
    (by
      intro p hp
      rcases hchange p (mem_sdiff.mp hp).1 with he | h
      · exact Or.inl he
      · exact Or.inr ⟨h.1, h.2.2⟩)
  have hs : (fun p : small => v p) = fun p : small => v' p := by
    funext p
    rcases hchange p (hsmallP p.property) with he | h
    · exact he
    · exact False.elim (h.2.1 p.property)
  unfold generalGSmallPrimeRecord
  rw [hl, hs]

/-- Removing small primes does not change the selected large-prime count. -/
theorem insidePositiveCount_sdiff_of_disjoint
    (P small inside : Finset ι) (hdisjoint : Disjoint inside small) (v : ι → ℕ) :
    insidePositiveCount (P \ small) inside v = insidePositiveCount P inside v := by
  unfold insidePositiveCount
  congr 1
  ext p
  simp only [mem_filter, mem_sdiff]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, fun hp => disjoint_left.mp hdisjoint h.2.1 hp⟩, h.2⟩

/-- The large source count survives any change restricted to small primes. -/
theorem insidePositiveCount_eq_of_small_change
    (P small inside : Finset ι) (hdisjoint : Disjoint inside small) (v v' : ι → ℕ)
    (hlarge : ∀ p ∈ P \ small, v' p = v p) :
    insidePositiveCount P inside v' = insidePositiveCount P inside v := by
  rw [← insidePositiveCount_sdiff_of_disjoint P small inside hdisjoint v',
    ← insidePositiveCount_sdiff_of_disjoint P small inside hdisjoint v]
  unfold insidePositiveCount
  congr 1
  ext p
  by_cases hp : p ∈ P \ small
  · simp only [mem_filter, hp, true_and, hlarge p hp]
  · simp only [mem_filter, hp, false_and]

theorem factorization_zero_off_small (d : ℕ) (small : Finset ℕ)
    (hd : d.primeFactors ⊆ small) {p : ℕ} (hp : p ∉ small) : d.factorization p = 0 := by
  by_contra h
  have hm : p ∈ d.factorization.support := Finsupp.mem_support_iff.mpr h
  exact hp (hd (by simpa only [Nat.support_factorization] using hm))

/-- Every d≤D uses only primes in the fixed small set {2,...,D}. -/
theorem primeFactors_subset_smallInterval {d D : ℕ} (hd : d ≤ D) :
    d.primeFactors ⊆ Icc 2 D := by
  intro p hp
  exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
    (Nat.le_of_mem_primeFactors hp).trans hd⟩

theorem large_primes_disjoint_smallInterval (inside : Finset ℕ) (D : ℕ)
    (hlarge : ∀ p ∈ inside, D < p) : Disjoint inside (Icc 2 D) := by
  apply disjoint_left.mpr
  intro p hp hps
  exact (not_lt_of_ge (mem_Icc.mp hps).2) (hlarge p hp)

/-- Actual multiplication changes only the named small exponents. -/
theorem profileProduct_generalG_smallRecord_mul
    (G : ℕ → ℕ) (a : ℕ) (ha : 0 < a) (hG0 : G 0 = 1) (hG1 : G 1 = a)
    (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0) (P small inside : Finset ℕ)
    (hsmallP : small ⊆ P) (hP : n.primeFactors ⊆ P)
    (hdsmall : d.primeFactors ⊆ small) (hdisjoint : Disjoint inside small) :
    (LambertDigits.Digits.Foundation.Resonant.profileProduct G (n*d) : ℝ) =
      (a : ℝ) ^ insidePositiveCount P inside n.factorization *
        (generalGSmallPrimeRecord P small inside n.factorization).correction
          (fun r => (G r : ℝ)) a (fun p r => r+d.factorization p) := by
  have hnd : (n*d).primeFactors ⊆ P := by
    rw [Nat.primeFactors_mul hn hd]
    exact union_subset hP (hdsmall.trans hsmallP)
  rw [profileProduct_eq_fixed_support G hG0 (n*d) P hnd, Nat.cast_prod]
  have h := generalG_smallPrime_factorization P small inside hsmallP
    n.factorization (n*d).factorization (fun p r => r+d.factorization p)
    (by
      intro p hp
      simp only [Nat.factorization_mul hn hd, Finsupp.add_apply,
        factorization_zero_off_small d small hdsmall (mem_sdiff.mp hp).2, add_zero])
    (by intro p; simp only [Nat.factorization_mul hn hd, Finsupp.add_apply])
    (fun r => (G r : ℝ)) a (by exact_mod_cast ha.ne')
    (by exact_mod_cast hG0) (by exact_mod_cast hG1)
  rwa [insidePositiveCount_sdiff_of_disjoint P small inside hdisjoint] at h

/-- Exact division by d subtracts only the recorded small exponents. No
inside singleton count or selected prime identity is added to W. -/
theorem profileProduct_generalG_smallRecord_div
    (G : ℕ → ℕ) (a : ℕ) (ha : 0 < a) (hG0 : G 0 = 1) (hG1 : G 1 = a)
    (n d : ℕ) (hn : n ≠ 0) (hdiv : d ∣ n) (P small inside : Finset ℕ)
    (hsmallP : small ⊆ P) (hP : n.primeFactors ⊆ P)
    (hdsmall : d.primeFactors ⊆ small) (hdisjoint : Disjoint inside small) :
    (LambertDigits.Digits.Foundation.Resonant.profileProduct G (n/d) : ℝ) =
      (a : ℝ) ^ insidePositiveCount P inside n.factorization *
        (generalGSmallPrimeRecord P small inside n.factorization).correction
          (fun r => (G r : ℝ)) a (fun p r => r-d.factorization p) := by
  have hnd : (n/d).primeFactors ⊆ P :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdiv) hn).trans hP
  rw [profileProduct_eq_fixed_support G hG0 (n/d) P hnd, Nat.cast_prod]
  have h := generalG_smallPrime_factorization P small inside hsmallP
    n.factorization (n/d).factorization (fun p r => r-d.factorization p)
    (by
      intro p hp
      simp only [Nat.factorization_div hdiv, Finsupp.tsub_apply,
        factorization_zero_off_small d small hdsmall (mem_sdiff.mp hp).2, Nat.sub_zero])
    (by intro p; simp only [Nat.factorization_div hdiv, Finsupp.tsub_apply])
    (fun r => (G r : ℝ)) a (by exact_mod_cast ha.ne')
    (by exact_mod_cast hG0) (by exact_mod_cast hG1)
  rwa [insidePositiveCount_sdiff_of_disjoint P small inside hdisjoint] at h

end
end LambertDigits.Digits.Foundation.EntropyTransfer
