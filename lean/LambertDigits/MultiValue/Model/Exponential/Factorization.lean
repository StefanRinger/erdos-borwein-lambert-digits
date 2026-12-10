import LambertDigits.MultiValue.Model.Exponential.RemainderRecords

/-! # Exact multivalue window factorization

each large active prime is extracted once in its
own class, and a repeated prime is corrected by its actual local factor
 divided by the extracted value. The small-prime splitting proof is copied
from `LambertDigits.Normality.Divergence.Exponential.Factorization`; all existing sources stay unchanged.
-/

namespace LambertDigits.MultiValue.Model.Exponential

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks
open scoped Classical

variable {rank : ℕ} {a : Fin rank → ℕ}

def paperSmallProduct (d : MultiValueData a) (D n : ℕ) : ℝ :=
  ∏ p ∈ D.primesLE, (d.localFactor p (n.factorization p) : ℝ)

def paperLargeProduct (d : MultiValueData a) (D n : ℕ) : ℝ :=
  ∏ p ∈ paperLargePrimes D n, (d.G p (n.factorization p) : ℝ)

def paperLargeClassPrimes (d : MultiValueData a) (D n : ℕ) (b : Fin rank) : Finset ℕ :=
  (paperLargePrimes D n).filter fun p => p ∈ d.P b

/-- Exact factorization component.
The actual coefficient products split into the full small-prime factor
and the large ordinary local factors.
-/
theorem coeff_eq_small_mul_large (d : MultiValueData a) (D n : ℕ)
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
        simp only [MultiValueData.localFactor, if_neg (Finset.mem_sdiff.mp hp).2,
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
    simp only [MultiValueData.localFactor, if_pos hp]
  have hfull : (d.coeff n : ℝ) =
      ∏ p ∈ T, (d.localFactor p (n.factorization p) : ℝ) := by
    rw [← Finset.prod_sdiff hST, hordinary, hexceptional]
    simp only [MultiValueData.coeff, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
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
  simp only [MultiValueData.localFactor, if_neg hpS, Int.cast_natCast]

/-- every large active prime is extracted once,
including repeated primes, whose record compensates by the exact quotient.
-/
theorem paper_large_local_factor (d : MultiValueData a) (D n p : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (hp : p ∈ paperLargePrimes D n) :
    (d.G p (n.factorization p) : ℝ) =
      paperClassValue a (paperClassLabel d p) *
        (if 2 ≤ n.factorization p then
          (d.G p (n.factorization p) : ℝ) / paperClassValue a (paperClassLabel d p)
        else 1) := by
  have hpD := (Finset.mem_filter.mp hp).2
  have hpS : p ∉ d.S₀ := by intro hpS; exact (not_le_of_gt hpD) (hS p hpS)
  have hvpos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp).1)
  have hfirst : paperClassValue a (paperClassLabel d p) ≠ 0 :=
    (paperClassValue_pos d _).ne'
  by_cases hv : n.factorization p = 1
  · by_cases hactive : p ∈ d.P₀
    · obtain ⟨b, hb⟩ := hactive
      simp [hv, paperClassLabel_of_mem d hb, paperClassValue, d.G_one_active b p hb]
    · simp [hv, paperClassLabel_of_not_mem d hactive, paperClassValue,
        d.G_one_inactive p (paperLargePrimes_prime hp) hpS hactive]
  · have hv2 : 2 ≤ n.factorization p := by omega
    simp only [if_pos hv2]
    field_simp

/-- the entire large-prime product is the
product of all class powers times the repeated-prime correction.
-/
theorem paperLargeProduct_eq_classes_mul_repeated (d : MultiValueData a) (D n : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) :
    paperLargeProduct d D n =
      (∏ b : Fin rank, (a b : ℝ) ^ (paperLargeClassPrimes d D n b).card) *
        ∏ p ∈ paperRepeatedPrimes D n,
          (d.G p (n.factorization p) : ℝ) / paperClassValue a (paperClassLabel d p) := by
  have hclasses : (∏ p ∈ paperLargePrimes D n,
      paperClassValue a (paperClassLabel d p)) =
      ∏ b : Fin rank, (a b : ℝ) ^ (paperLargeClassPrimes d D n b).card := by
    simp_rw [paperClassValue_eq_product d]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro b _
    rw [← Finset.prod_filter, Finset.prod_const]
    rfl
  calc
    _ = ∏ p ∈ paperLargePrimes D n,
        paperClassValue a (paperClassLabel d p) *
          (if 2 ≤ n.factorization p then
            (d.G p (n.factorization p) : ℝ) / paperClassValue a (paperClassLabel d p)
          else 1) :=
      Finset.prod_congr rfl (fun p hp => paper_large_local_factor d D n p hS hp)
    _ = _ := by
      rw [Finset.prod_mul_distrib, hclasses, ← Finset.prod_filter]
      rfl

/-- each class count splits into its window
count and its outside-window count, on the same positive source.
-/
theorem paperLargeClass_count_split (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (b : Fin rank) (n : ℕ) (hn : 0 < n)
    (hP : ∀ p ∈ P b, p ∈ d.P b) (hPD : ∀ p ∈ P b, D < p) :
    (paperLargeClassPrimes d D n b).card =
      ((P b).filter (fun p => p ∣ n)).card +
        (paperOutsideClassPrimes d D P b n).card := by
  have hinside : (paperLargeClassPrimes d D n b).filter (fun p => p ∈ P b) =
      (P b).filter (fun p => p ∣ n) := by
    ext p
    simp only [paperLargeClassPrimes, paperLargePrimes, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hsupp, hpD⟩, hactive⟩, hpP⟩
      exact ⟨hpP, Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hsupp)⟩
    · rintro ⟨hpP, hpdvd⟩
      have hvpos := (d.P_prime b p (hP p hpP)).factorization_pos_of_dvd hn.ne' hpdvd
      exact ⟨⟨⟨Finsupp.mem_support_iff.mpr hvpos.ne', hPD p hpP⟩, hP p hpP⟩, hpP⟩
  have houtside : (paperLargeClassPrimes d D n b).filter (fun p => p ∉ P b) =
      paperOutsideClassPrimes d D P b n := by
    ext p
    simp [paperLargeClassPrimes, paperOutsideClassPrimes, and_assoc]
  have h := Finset.card_filter_add_card_filter_not (s := paperLargeClassPrimes d D n b)
    (fun p => p ∈ P b)
  rw [hinside, houtside] at h
  exact h.symm

/-- the class-labelled multiset evaluates to
exactly the repeated-prime correction product.
-/
theorem paperRestRecord_repeated_product (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) :
    ((paperRestRecord d D P n).repeatedLarge.map (paperRepeatedWeight a)).prod =
      ∏ p ∈ paperRepeatedPrimes D n,
        (d.G p (n.factorization p) : ℝ) / paperClassValue a (paperClassLabel d p) := by
  simp only [paperRestRecord, Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  rfl

/-- the residual scalar at dilation one keeps
all outside class powers, small local factors, and repeated-prime corrections.
-/
theorem paperRestRecord_value_one (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) :
    (paperRestRecord d D P n).value d 1 =
      (∏ b : Fin rank, (a b : ℝ) ^ (paperOutsideClassPrimes d D P b n).card) *
        paperSmallProduct d D n *
          ∏ p ∈ paperRepeatedPrimes D n,
            (d.G p (n.factorization p) : ℝ) / paperClassValue a (paperClassLabel d p) := by
  unfold PaperRestRecord.value
  rw [paperRestRecord_repeated_product]
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, Nat.sub_zero]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [paperRestRecord_smallValuation d D P n p (Nat.mem_primesLE.mp hp).1]

/-- the actual coefficient is the product of
all window class powers times its genuine multivalue remainder.
-/
theorem coeff_eq_class_counts_mul_paperRest (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    (hP : ∀ b, ∀ p ∈ P b, p ∈ d.P b)
    (hPD : ∀ b, ∀ p ∈ P b, D < p) :
    (d.coeff n : ℝ) =
      (∏ b : Fin rank, (a b : ℝ) ^ ((P b).filter (fun p => p ∣ n)).card) *
        (paperRestRecord d D P n).value d 1 := by
  rw [coeff_eq_small_mul_large d D n hS,
    paperLargeProduct_eq_classes_mul_repeated d D n hS, paperRestRecord_value_one]
  simp_rw [paperLargeClass_count_split d D P _ n hn (hP _) (hPD _), pow_add]
  rw [Finset.prod_mul_distrib]
  ring

#print axioms paper_large_local_factor
#print axioms paperLargeProduct_eq_classes_mul_repeated
#print axioms coeff_eq_class_counts_mul_paperRest

end
end LambertDigits.MultiValue.Model.Exponential
