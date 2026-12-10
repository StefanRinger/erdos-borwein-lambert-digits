import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic
import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftModel
import LambertDigits.NumberFields.Binary.Law.PrimeColors
import LambertDigits.Additive.Model.TameGlobalException

/-! # Exact weighted middle decomposition of the exponent

all actual prime multipliers are retained.

The common good set excludes squares of all large primes. The outer
remainder contains every exceptional zero valuation. In particular,
no potentially incorrect natural-number difference `E-E(1)` is formed.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law

/-- The arithmetic colored count is the weighted sum over the actual middle prime factors. -/
theorem weighted_window_prime_factors {ι : Type} [Fintype ι]
    (color : ℕ → ι) (weight : ι → ℕ) {X u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (hn : n ≠ 0) :
    weightedWindowCount (twoShiftPrimeWindow X u) color weight n =
      ∑ p ∈ n.primeFactors.filter (fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u),
        weight (color p) := by
  unfold weightedWindowCount
  rw [← sum_filter]
  congr 1
  ext p
  have hpow : 0 ≤ u ^ ((lambda X ^ 4)⁻¹) := Real.rpow_nonneg hu _
  simp only [twoShiftPrimeWindow, Finset.mem_filter, Nat.mem_primesLE,
    Nat.mem_primeFactors, P, meanBound, Nat.le_floor_iff hpow, hn, and_true]
  tauto

namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The true sum of all ordinary exponent weights in the common prime window. -/
def middleCount (X u : ℝ) (n : ℕ) : ℕ :=
  weightedWindowCount (twoShiftPrimeWindow X u) d.factors.primeColor Fin.val n

/-- Its integer two-site difference, with no truncated subtraction. -/
def middleDifference (X u : ℝ) (n b : ℕ) : ℤ :=
  weightedWindowDifference (twoShiftPrimeWindow X u) d.factors.primeColor Fin.val n b

def outsideExponent (X u : ℝ) (n : ℕ) : ℕ :=
  (∑ p ∈ d.factors.S₀, d.e p (n.factorization p)) +
    ∑ p ∈ (n.factorization.support \ d.factors.S₀).filter
      (fun p => p ∈ outsidePrimes X u), d.e p (n.factorization p)

theorem exponent_mean_outside {X u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) {n : ℕ} (hn : n ≠ 0)
    (hgood : ¬LambertDigits.Digits.Laws.HasLargeSquare (P X) n) :
    d.exponent n = t * d.middleCount X u n +
      d.outsideExponent X u n := by
  let mid : ℕ → Prop := fun p => P X < p ∧ (p : ℝ) ≤ meanBound X u
  have hset : (n.factorization.support \ d.factors.S₀).filter mid =
      n.primeFactors.filter mid := by
    ext p
    simp only [Nat.support_factorization]
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, fun hp => (not_lt_of_ge (hS p hp)) h.2.1⟩, h.2⟩
  have hmid : (∑ p ∈ (n.factorization.support \ d.factors.S₀).filter mid,
      d.e p (n.factorization p)) =
      t * d.middleCount X u n := by
    rw [hset, middleCount, weighted_window_prime_factors _ _ hu hn, Finset.mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hpf, hmid⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hpS : p ∉ d.factors.S₀ := fun hp => (not_lt_of_ge (hS p hp)) hmid.1
    rw [factorization_eq_one_of_no_large_square hn hpf hmid.1 hgood]
    by_cases hpP : p ∈ d.factors.P₀
    · rw [(d.ordinary_one_active p hpP).1, d.factors.primeColor_active hpP]
    · rw [(d.ordinary_one_inactive p hprime hpS hpP).1,
        d.factors.primeColor_inactive hpP, mul_zero]
  have hsplit := sum_filter_add_sum_filter_not (n.factorization.support \ d.factors.S₀)
    mid (fun p => d.e p (n.factorization p))
  rw [hmid] at hsplit
  have hout : (∑ p ∈ (n.factorization.support \ d.factors.S₀).filter (fun p => ¬ mid p),
      d.e p (n.factorization p)) =
      ∑ p ∈ (n.factorization.support \ d.factors.S₀).filter
        (fun p => p ∈ outsidePrimes X u), d.e p (n.factorization p) := by
    simp only [mid, outsidePrimes, Set.mem_setOf_eq, not_and_or, not_lt, not_le]
  rw [hout] at hsplit
  unfold PartiallyActiveData.exponent outsideExponent
  omega

private theorem outside_valuation_sum {X u : ℝ}
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) (n : ℕ) :
    (∑ p ∈ d.factors.S₀, n.factorization p) +
      (∑ p ∈ (n.factorization.support \ d.factors.S₀).filter
        (fun p => p ∈ outsidePrimes X u), n.factorization p) =
        OmegaIn (outsidePrimes X u) n := by
  let A := n.factorization.support.filter (fun p => p ∈ outsidePrimes X u)
  have hsmall : (∑ p ∈ d.factors.S₀ ∩ A, n.factorization p) =
      ∑ p ∈ d.factors.S₀, n.factorization p := by
    apply sum_subset inter_subset_left
    intro p hp hnot
    apply Finsupp.notMem_support_iff.mp
    intro hpf
    exact hnot (mem_inter.mpr ⟨hp, mem_filter.mpr ⟨hpf, Or.inl (hS p hp)⟩⟩)
  have hset : (n.factorization.support \ d.factors.S₀).filter
      (fun p => p ∈ outsidePrimes X u) = A \ d.factors.S₀ := by
    ext p
    simp only [A]
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [← hsmall, hset, inter_comm, sum_inter_add_sum_sdiff]
  rfl

theorem outside_exponent_le {X u : ℝ}
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) (n : ℕ) :
    (d.outsideExponent X u n : ℝ) ≤
      d.initialExponent + d.C * OmegaIn (outsidePrimes X u) n := by
  have hsmall := Finset.sum_le_sum (fun p hp => d.exponent_exceptional p hp (n.factorization p))
  have hlarge : (∑ p ∈ (n.factorization.support \ d.factors.S₀).filter
      (fun p => p ∈ outsidePrimes X u), (d.e p (n.factorization p) : ℝ)) ≤
      ∑ p ∈ (n.factorization.support \ d.factors.S₀).filter
        (fun p => p ∈ outsidePrimes X u), d.C * n.factorization p := by
    apply sum_le_sum
    intro p hp
    have hpf := mem_sdiff.mp (mem_filter.mp hp).1
    exact d.exponent_ordinary p (Nat.prime_of_mem_primeFactors
      (by simpa only [Nat.support_factorization] using hpf.1)) hpf.2 _
  have hv := d.outside_valuation_sum (u := u) hS n
  have hvR : (∑ p ∈ d.factors.S₀, (n.factorization p : ℝ)) +
      (∑ p ∈ (n.factorization.support \ d.factors.S₀).filter
        (fun p => p ∈ outsidePrimes X u), (n.factorization p : ℝ)) =
        OmegaIn (outsidePrimes X u) n := by exact_mod_cast hv
  simp only [sum_add_distrib, ← mul_sum] at hsmall hlarge
  unfold outsideExponent initialExponent
  push_cast
  have hcv := congrArg (fun x : ℝ => d.C * x) hvR
  nlinarith only [hsmall, hlarge, hcv]

def outsideRemainderCap (X u : ℝ) (n : ℕ) : ℝ :=
  min (d.outsideExponent X u n : ℝ) (d.initialExponent + d.C * w X)

def outsideRemainderDelta (X u : ℝ) (n b : ℕ) : ℝ :=
  d.outsideRemainderCap X u (n + b) - d.outsideRemainderCap X u n

theorem outside_remainder_delta_abs_le (X u : ℝ) (n b : ℕ) :
    |d.outsideRemainderDelta X u n b| ≤ d.initialExponent + d.C * w X := by
  have hC : 0 ≤ d.C := zero_le_one.trans d.one_le_C
  have hpos (m : ℕ) : 0 ≤ d.outsideRemainderCap X u m := by
    unfold outsideRemainderCap
    exact le_min (Nat.cast_nonneg _) (by positivity)
  have hle (m : ℕ) : d.outsideRemainderCap X u m ≤ d.initialExponent + d.C * w X :=
    min_le_right _ _
  unfold outsideRemainderDelta
  exact abs_le.mpr ⟨by linarith [hpos (n + b), hle n],
    by linarith [hpos n, hle (n + b)]⟩

theorem outside_remainder_cap_eq_on_global_omega_good {X u : ℝ}
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) {n b : ℕ}
    (hg : LambertDigits.Additive.Model.globalOmegaGood X u n) (hb : b ≤ H X) :
    d.outsideRemainderCap X u (n + b) = d.outsideExponent X u (n + b) := by
  apply min_eq_left
  have hC : 0 ≤ d.C := zero_le_one.trans d.one_le_C
  have hΩ : (OmegaIn (outsidePrimes X u) (n + b) : ℝ) ≤ (w X : ℝ) := by
    exact_mod_cast (hg b (mem_range.mpr (by omega))).2
  exact (d.outside_exponent_le hS (n + b)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΩ hC))

/-- Exact difference with a controlled remainder; all large prime
squares remain in the common exclusion. -/
theorem exponent_difference_on_global_omega_good {X u : ℝ} (hu : 0 ≤ u)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) {n b : ℕ} (hn : 0 < n)
    (hg : LambertDigits.Additive.Model.globalOmegaGood X u n) (hb : b ≤ H X) :
    (d.exponent (n + b) : ℝ) - (d.exponent n : ℝ) =
      (t : ℝ) * (d.middleDifference X u n b : ℝ) +
        d.outsideRemainderDelta X u n b := by
  have hzero := hg 0 (mem_range.mpr (Nat.zero_lt_succ _))
  simp only [Nat.add_zero] at hzero
  have hrzero := d.outside_remainder_cap_eq_on_global_omega_good hS hg (Nat.zero_le (H X))
  simp only [Nat.add_zero] at hrzero
  rw [d.exponent_mean_outside hu hS (by omega) (hg b (mem_range.mpr (by omega))).1,
    d.exponent_mean_outside hu hS hn.ne' hzero.1]
  simp only [Nat.cast_add, Nat.cast_mul, outsideRemainderDelta,
    d.outside_remainder_cap_eq_on_global_omega_good hS hg hb, hrzero,
    middleDifference, weightedWindowDifference, middleCount, Int.cast_sub, Int.cast_natCast]
  ring

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law

#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.exponent_mean_outside
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.outside_exponent_le
#print axioms LambertDigits.NumberFields.Binary.Law.PartiallyActiveData.exponent_difference_on_global_omega_good
