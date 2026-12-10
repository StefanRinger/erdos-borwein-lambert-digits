import LambertDigits.Normality.Divergence.Exponential.RemainderRecords

/-!
# Exact local product factorization for the divergence class

The complete exceptional product,
including every H_p(0), remains explicit. No prime-density input is used.
-/

namespace LambertDigits.Normality.Divergence.Exponential

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks
open scoped Classical

variable {a : ℕ}

def paperSmallProduct (d : MStarDataDiv a) (D n : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, (d.localFactor p (n.factorization p) : ℝ)

def paperLargeProduct (d : MStarDataDiv a) (D n : ℕ) : ℝ :=
  ∏ p ∈ paperLargePrimes D n, (d.G p (n.factorization p) : ℝ)

def paperLargeActivePrimes (d : MStarDataDiv a) (D n : ℕ) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => p ∈ d.P₀

/-- Paper: F:structure, exact factorization component.
The actual coefficient products split into the full small-prime factor
and the large ordinary local factors.
-/
theorem coeff_eq_small_mul_large (d : MStarDataDiv a) (D n : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) :
    (d.coeff n : ℝ) = paperSmallProduct d D n * paperLargeProduct d D n := by
  let T := D.primesLE ∪ n.factorization.support
  have hTprime (p : ℕ) (hp : p ∈ T) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Nat.mem_primesLE.mp hp).2
    · apply Nat.prime_of_mem_primeFactors
      simpa only [Nat.support_factorization] using hp
  have hST : d.S₀ ⊆ T := by
    intro p hp
    exact Finset.mem_union.mpr (Or.inl (Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩))
  have hordinary : (∏ p ∈ T \ d.S₀, (d.localFactor p (n.factorization p) : ℝ)) =
      ∏ p ∈ n.factorization.support \ d.S₀, (d.G p (n.factorization p) : ℝ) := by
    calc
      _ = ∏ p ∈ T \ d.S₀, (d.G p (n.factorization p) : ℝ) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp only [MStarDataDiv.localFactor, if_neg (Finset.mem_sdiff.mp hp).2,
          Int.cast_natCast]
      _ = _ := by
        symm
        apply Finset.prod_subset
        · intro p hp
          obtain ⟨hsupp, hnotS⟩ := Finset.mem_sdiff.mp hp
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hsupp), hnotS⟩
        · intro p hp hnot
          have hp' := Finset.mem_sdiff.mp hp
          have hnotSupp : p ∉ n.factorization.support := by
            intro hsupp
            exact hnot (Finset.mem_sdiff.mpr ⟨hsupp, hp'.2⟩)
          rw [Finsupp.notMem_support_iff.mp hnotSupp,
            d.G_zero p (hTprime p hp'.1) hp'.2]
          norm_num
  have hexceptional : (∏ p ∈ d.S₀, (d.localFactor p (n.factorization p) : ℝ)) =
      ∏ p ∈ d.S₀, (d.H p (n.factorization p) : ℝ) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [MStarDataDiv.localFactor, if_pos hp]
  have hfull : (d.coeff n : ℝ) =
      ∏ p ∈ T, (d.localFactor p (n.factorization p) : ℝ) := by
    rw [← Finset.prod_sdiff hST, hordinary, hexceptional]
    simp only [MStarDataDiv.coeff, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    ring
  have hsmall : T.filter (fun p => p ≤ D) = D.primesLE := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpD, hTprime p hpT⟩
    · intro hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union.mpr (Or.inl hp), (Nat.mem_primesLE.mp hp).1⟩
  have hlarge : T.filter (fun p => ¬p ≤ D) = paperLargePrimes D n := by
    ext p
    simp only [T, paperLargePrimes, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hnotD⟩
      · exact False.elim (hnotD (Nat.mem_primesLE.mp hp).1)
      · exact ⟨hp, by omega⟩
    · rintro ⟨hp, hpD⟩
      exact ⟨Or.inr hp, by omega⟩
  rw [hfull, ← Finset.prod_filter_mul_prod_filter_not T (fun p => p ≤ D), hsmall, hlarge]
  unfold paperSmallProduct paperLargeProduct
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpD := (Finset.mem_filter.mp hp).2
  have hpS : p ∉ d.S₀ := by intro hpS; exact (not_le_of_gt hpD) (hS p hpS)
  simp only [MStarDataDiv.localFactor, if_neg hpS, Int.cast_natCast]

/-- Paper: F:structure, exact factorization component.
Every large active occurrence is extracted exactly once; the repeated
local datum explicitly compensates for the extraction.
-/
theorem paper_large_local_factor (d : MStarDataDiv a) (D n p : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (hp : p ∈ paperLargePrimes D n) :
    (d.G p (n.factorization p) : ℝ) =
      (if p ∈ d.P₀ then (a : ℝ) else 1) *
        (if 2 ≤ n.factorization p then
          (d.G p (n.factorization p) : ℝ) / (if p ∈ d.P₀ then (a : ℝ) else 1)
        else 1) := by
  have hpD := (Finset.mem_filter.mp hp).2
  have hpS : p ∉ d.S₀ := by intro hpS; exact (not_le_of_gt hpD) (hS p hpS)
  have hvpos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp).1)
  have ha : (a : ℝ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 by have := d.two_le_a; omega)
  by_cases hv : n.factorization p = 1
  · by_cases hactive : p ∈ d.P₀
    · simp [hactive, hv, d.G_one_active p hactive]
    · simp [hactive, hv,
        d.G_one_inactive p (paperLargePrimes_prime hp) hpS hactive]
  · have hv2 : 2 ≤ n.factorization p := by omega
    by_cases hactive : p ∈ d.P₀
    · simp only [if_pos hv2, if_pos hactive]
      field_simp
    · simp [hv2, hactive]

/-- Paper: F:structure, exact local product identity.
-/
theorem paperLargeProduct_eq_active_mul_repeated (d : MStarDataDiv a) (D n : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) :
    paperLargeProduct d D n =
      (a : ℝ) ^ (paperLargeActivePrimes d D n).card *
        ∏ p ∈ paperRepeatedPrimes D n,
          (d.G p (n.factorization p) : ℝ) / (if p ∈ d.P₀ then (a : ℝ) else 1) := by
  calc
    _ = ∏ p ∈ paperLargePrimes D n,
        (if p ∈ d.P₀ then (a : ℝ) else 1) *
          (if 2 ≤ n.factorization p then
            (d.G p (n.factorization p) : ℝ) / (if p ∈ d.P₀ then (a : ℝ) else 1)
          else 1) := by
      exact Finset.prod_congr rfl (fun p hp => paper_large_local_factor d D n p hS hp)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
        Finset.prod_const]
      rfl

/-- Paper: F:structure, exact local product identity.
-/
theorem paperLargeActive_count_split (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hP : ∀ p ∈ P, p ∈ d.P₀) (hPD : ∀ p ∈ P, D < p) :
    (paperLargeActivePrimes d D n).card =
      LambertDigits.Digits.Foundation.Resonant.primeCountIn P n +
        (paperOutsideActivePrimes d D P n).card := by
  have hinside : (paperLargeActivePrimes d D n).filter (fun p => p ∈ P) =
      P.filter (fun p => p ∣ n) := by
    ext p
    simp only [paperLargeActivePrimes, paperLargePrimes, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hsupp, hpD⟩, hactive⟩, hpP⟩
      exact ⟨hpP, Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hsupp)⟩
    · rintro ⟨hpP, hpdvd⟩
      have hvpos := (d.P₀_prime p (hP p hpP)).factorization_pos_of_dvd hn.ne' hpdvd
      exact ⟨⟨⟨Finsupp.mem_support_iff.mpr hvpos.ne', hPD p hpP⟩, hP p hpP⟩, hpP⟩
  have houtside : (paperLargeActivePrimes d D n).filter (fun p => p ∉ P) =
      paperOutsideActivePrimes d D P n := by
    ext p
    simp [paperLargeActivePrimes, paperOutsideActivePrimes, and_assoc]
  have h := Finset.card_filter_add_card_filter_not (s := paperLargeActivePrimes d D n)
    (fun p => p ∈ P)
  rw [hinside, houtside] at h
  exact h.symm

/-- Paper: F:structure, exact local product identity.
-/
theorem paperRestRecord_repeated_product (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) :
    ((paperRestRecord d D P n).repeatedLarge.map (paperRepeatedWeight a)).prod =
      ∏ p ∈ paperRepeatedPrimes D n,
        (d.G p (n.factorization p) : ℝ) / (if p ∈ d.P₀ then (a : ℝ) else 1) := by
  simp only [paperRestRecord, Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases hactive : p ∈ d.P₀ <;> simp [paperRepeatedWeight, hactive]

/-- Paper: F:structure, exact local product identity.
-/
theorem paperRestRecord_value_one (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) :
    (paperRestRecord d D P n).value d 1 =
      (a : ℝ) ^ (paperOutsideActivePrimes d D P n).card * paperSmallProduct d D n *
        ∏ p ∈ paperRepeatedPrimes D n,
          (d.G p (n.factorization p) : ℝ) / (if p ∈ d.P₀ then (a : ℝ) else 1) := by
  unfold PaperRestRecord.value
  rw [paperRestRecord_repeated_product]
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [paperRestRecord_smallValuation d D P n p (Nat.mem_primesLE.mp hp).1]

/-- Paper: F:structure, exact factorization component.
`F:structure` at the actual positive coefficient argument, with the
literal V and Q remainder and all small local factors.
-/
theorem coeff_eq_count_mul_paperRest (d : MStarDataDiv a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hP : ∀ p ∈ P, p ∈ d.P₀) (hPD : ∀ p ∈ P, D < p) :
    (d.coeff n : ℝ) = (a : ℝ) ^ LambertDigits.Digits.Foundation.Resonant.primeCountIn P n *
      (paperRestRecord d D P n).value d 1 := by
  rw [coeff_eq_small_mul_large d D n hS,
    paperLargeProduct_eq_active_mul_repeated d D n hS,
    paperLargeActive_count_split d D P n hn hP hPD,
    paperRestRecord_value_one, pow_add]
  ring

end

end LambertDigits.Normality.Divergence.Exponential
