import LambertDigits.Resonance.ProfileSites

/-! # Recovering prime exponent multisets at a dilated site -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential (large_valuation_mul valuation_mul_sub_left)

variable {rank D r m n : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
variable {P : Fin rank → Finset ℕ} {W : PaperRestRecord rank D} {z : Fin rank → ℕ}

/-- Local arithmetic conditions on the active prime window and the dilation. -/
structure Window (d : MultiValueData a) (D : ℕ) (P : Fin rank → Finset ℕ) (r : ℕ) : Prop where
  pos : 0 < r
  le : r ≤ D
  small : ∀ p ∈ d.S₀, p ≤ D
  subset : ∀ b, ∀ p ∈ P b, p ∈ d.P b
  large : ∀ b, ∀ p ∈ P b, D < p

/-- A positive quotient realizing the observed record and counts. -/
structure Realizes (d : MultiValueData a) (P : Fin rank → Finset ℕ) (r : ℕ)
    (W : PaperRestRecord rank D) (z : Fin rank → ℕ) (n : ℕ) : Prop where
  pos : 0 < n
  record : paperRestRecord d D P (r * n) = W
  counts : siteCounts P (r * n) = z

theorem Realizes.coeff_eq (h : Realizes d P r W z n) (hw : Window d D P r) :
    (d.coeff n : ℝ) = (∏ b, (a b : ℝ) ^ z b) * W.value d r := by
  rw [← h.counts, ← h.record]
  exact coeff_eq_offsetCount_mul_paperRest d D P r n hw.pos hw.le h.pos hw.small hw.subset hw.large

theorem Realizes.valuation (h : Realizes d P r W z n) (hw : Window d D P r)
    (p : ℕ) (hp : p ≤ D) :
    W.smallValuation p - r.factorization p = n.factorization p := by
  rw [← h.record, paperRestRecord_smallValuation d D P _ p hp, valuation_mul_sub_left hw.pos h.pos]

theorem Realizes.stat (h : Realizes d P r W z n) (hw : Window d D P r)
    (b : Fin rank) (F : ℕ → ℤ) (h0 : F 0 = 0) :
    valueSum (d.P b) F n = recordSum d b F W r z := by
  rw [valueSum_split d b F h0 D n, recordSum, add_assoc]
  congr 1
  · apply sum_congr rfl
    intro p hp
    rw [h.valuation hw p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1]
  · rw [← h.record, ← h.counts, ← largeSum d b F D P (Nat.mul_pos hw.pos h.pos)
      (hw.subset b) (hw.large b)]
    unfold paperLargeClassPrimes
    rw [paperLargePrimes_mul hw.pos hw.le h.pos]
    apply sum_congr rfl
    intro p hp
    rw [large_valuation_mul hw.pos hw.le h.pos (mem_filter.mp (mem_filter.mp hp).1).2]

theorem Realizes.exponents_eq (hm : Realizes d P r W z m) (hn : Realizes d P r W z n)
    (hw : Window d D P r) (b : Fin rank) : exponents (d.P b) m = exponents (d.P b) n :=
  exponents_eq_of_valueSum (fun F hF => (hm.stat hw b F hF).trans (hn.stat hw b F hF).symm)

theorem Realizes.count_eq (hm : Realizes d P r W z m) (hn : Realizes d P r W z n)
    (hw : Window d D P r) {b : Fin rank} {f : ℕ → ℕ} (hf : IsCountOn (d.P b) f) :
    f m = f n := by
  apply Nat.cast_injective (R := ℤ)
  rcases hf with rfl | rfl
  · rw [← valueSum_distinct, ← valueSum_distinct, hm.stat hw b _ (by simp),
      hn.stat hw b _ (by simp)]
  · rw [← valueSum_total, ← valueSum_total, hm.stat hw b _ (by simp),
      hn.stat hw b _ (by simp)]

theorem Realizes.squarefree (h : Realizes d P r W z n) (hw : Window d D P r)
    (hc : Clean W r) : Squarefree n := by
  apply (Nat.squarefree_iff_factorization_le_one h.pos.ne').mpr
  intro p
  by_contra! hp
  have hpL : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
  by_cases hpD : p ≤ D
  · have hzero := h.valuation hw p hpD
    rw [Nat.sub_eq_zero_of_le (hc.2 p (Nat.mem_primesLE.mpr ⟨hpD,hp'⟩))] at hzero
    omega
  · have hrep : p ∈ paperRepeatedPrimes D n :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hpL, lt_of_not_ge hpD⟩, hp⟩
    have he := hc.1
    rw [← h.record, paperRestRecord_repeatedLarge_mul d P hw.pos hw.le h.pos] at he
    simp only [paperRestRecord, Multiset.map_eq_zero, Finset.val_eq_zero] at he
    exact (notMem_empty p) (he ▸ hrep)

theorem Realizes.count_clean (h : Realizes d P r W z n) (hw : Window d D P r)
    (hc : Clean W r) {b : Fin rank} {f : ℕ → ℕ} (hf : IsCountOn (d.P b) f) :
    f n = z b + W.outsideClassCount b := by
  apply Nat.cast_injective (R := ℤ)
  rw [hf.squarefree (h.squarefree hw hc), ← valueSum_distinct, h.stat hw b _ (by simp),
    hc.recordSum_eq d b _ (by simp) (by simp)]

theorem Clean.value (hc : Clean W r) (hw : Window d D P r) :
    W.value d r = (d.coeff 1 : ℝ) * ∏ b, (a b : ℝ) ^ W.outsideClassCount b := by
  have he : (∏ p ∈ D.primesLE, (d.localFactor p (W.smallValuation p - r.factorization p) : ℝ))
      = (d.coeff 1 : ℝ) := by
    rw [← small_factor_product_zero d D hw.small]
    apply prod_congr rfl
    intro p hp
    rw [Nat.sub_eq_zero_of_le (hc.2 p hp)]
  rw [PaperRestRecord.value, hc.1, Multiset.map_zero, Multiset.prod_zero, mul_one, he]
  ring

/-- In the all-prime case the complementary set of primes is empty or another class. -/
def OtherClass (d : MultiValueData a) (b : Fin rank) : Prop :=
  (∀ p : ℕ, p.Prime → p ∈ d.P b) ∨
    ∃ i : Fin rank, ∀ p : ℕ, p.Prime → (p ∉ d.P b ↔ p ∈ d.P i)

private theorem exponents_empty {Q : Set ℕ} (hQ : ∀ p : ℕ, p.Prime → p ∉ Q)
    (n : ℕ) : exponents Q n = 0 := by
  have hz : n.primeFactors.filter (fun p => p ∈ Q) = ∅ :=
    filter_eq_empty_iff.mpr (fun p hp => hQ p (Nat.prime_of_mem_primeFactors hp))
  rw [exponents, hz, Finset.empty_val, Multiset.map_zero]

private theorem exponents_congr {Q U : Set ℕ}
    (h : ∀ p : ℕ, p.Prime → (p ∈ Q ↔ p ∈ U)) (n : ℕ) :
    exponents Q n = exponents U n := by
  have he : n.primeFactors.filter (fun p => p ∈ Q) = n.primeFactors.filter (fun p => p ∈ U) :=
    filter_congr (fun p hp => h p (Nat.prime_of_mem_primeFactors hp))
  rw [exponents, exponents, he]

theorem Realizes.exponents_compl_eq (hm : Realizes d P r W z m) (hn : Realizes d P r W z n)
    (hw : Window d D P r) {b : Fin rank} (hb : OtherClass d b) :
    exponents (d.P b)ᶜ m = exponents (d.P b)ᶜ n := by
  rcases hb with hb | ⟨i,hi⟩
  · have he := exponents_empty (Q := (d.P b)ᶜ) (fun p hp h => h (hb p hp))
    rw [he, he]
  · have he := exponents_congr (Q := (d.P b)ᶜ) (U := d.P i) hi
    rw [he, he, hm.exponents_eq hn hw i]

end LambertDigits.Resonance.Lattice
