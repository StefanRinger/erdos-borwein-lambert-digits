import LambertDigits.Applications.Classical.IdealsDirichlet
import LambertDigits.Applications.Classical.IdealsLogRemainder
import LambertDigits.Applications.Classical.IdealsMStar

/-!
# A uniform logarithmic error for the actual local prime weights

This part uses the actual inertia degrees and their proved degree formula.
Summability of the error majorant is independent of s. The connection to
the exact Euler-factor identity follows afterward.
-/

noncomputable section
open Filter Finset
open scoped Topology NumberField BigOperators Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

def idealLocalLog (s : ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin (idealPrimeNumber K p),
    -Real.log (1 - ((p : ℝ) ^ (-s)) ^ (idealPrimeWeights K p i))

def idealLocalFirstTerm (s : ℝ) (p : ℕ) : ℝ :=
  ∑ i : Fin (idealPrimeNumber K p),
    if idealPrimeWeights K p i = 1 then (p : ℝ) ^ (-s) else 0

theorem idealPrimeNumber_le_degree {p : ℕ} (hp : p.Prime) :
    idealPrimeNumber K p ≤ Module.finrank ℚ K :=
  (dimension_le_sum_weights (idealPrimeWeights K p)
    (idealPrimeWeights_pos K p)).trans (idealPrimeWeights_sum_le K hp)

theorem idealLocalLog_nonneg {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ idealLocalLog K s p := by
  obtain ⟨hqpos, hqhalf⟩ := prime_rpow_neg_pos_le_half hp hs
  apply Finset.sum_nonneg
  intro i _
  have hpow := pow_le_of_le_one hqpos.le (show (p : ℝ) ^ (-s) ≤ 1 by linarith)
    (Nat.ne_of_gt (idealPrimeWeights_pos K p i))
  exact (negLog_one_sub_le_two_mul (pow_nonneg hqpos.le _)
    (hpow.trans hqhalf)).1

theorem idealLocalLog_le_degree {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    idealLocalLog K s p ≤ (Module.finrank ℚ K : ℝ) := by
  obtain ⟨hqpos, hqhalf⟩ := prime_rpow_neg_pos_le_half hp hs
  calc
    idealLocalLog K s p ≤ ∑ _i : Fin (idealPrimeNumber K p), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hpow := pow_le_of_le_one hqpos.le (show (p : ℝ) ^ (-s) ≤ 1 by linarith)
        (Nat.ne_of_gt (idealPrimeWeights_pos K p i))
      have hh := (negLog_one_sub_le_two_mul (pow_nonneg hqpos.le _)
        (hpow.trans hqhalf)).2
      linarith
    _ = idealPrimeNumber K p := by simp
    _ ≤ Module.finrank ℚ K := Nat.cast_le.mpr (idealPrimeNumber_le_degree K hp)

theorem idealLocalLog_error {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    |idealLocalLog K s p - idealLocalFirstTerm K s p| ≤
      (2 * Module.finrank ℚ K : ℝ) * ((p : ℝ) ^ (-s)) ^ 2 := by
  obtain ⟨hqpos, hqhalf⟩ := prime_rpow_neg_pos_le_half hp hs
  rw [idealLocalLog, idealLocalFirstTerm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (idealPrimeNumber K p),
        |-Real.log (1 - ((p : ℝ) ^ (-s)) ^ (idealPrimeWeights K p i)) -
          (if idealPrimeWeights K p i = 1 then (p : ℝ) ^ (-s) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (idealPrimeNumber K p), 2 * ((p : ℝ) ^ (-s)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact negLog_one_sub_pow_error hqpos.le hqhalf (idealPrimeWeights_pos K p i)
    _ = (2 * idealPrimeNumber K p : ℝ) * ((p : ℝ) ^ (-s)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hh : (idealPrimeNumber K p : ℝ) ≤ Module.finrank ℚ K :=
        Nat.cast_le.mpr (idealPrimeNumber_le_degree K hp)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _)

theorem idealLocalFirstTerm_galois [IsGalois ℚ K] {p : ℕ} (hp : p.Prime)
    (hnot : p ∉ idealRamifiedPrimes K) (s : ℝ) :
    idealLocalFirstTerm K s p = (Module.finrank ℚ K : ℝ) *
      (if p ∈ idealCompletelySplitPrimes K then (p : ℝ) ^ (-s) else 0) := by
  obtain ⟨f, hf, hweights, hdeg⟩ := idealPrimeWeights_galois_unramified K hp hnot
  have hmem : p ∈ idealCompletelySplitPrimes K ↔ f = 1 := by
    rw [idealCompletelySplitPrimes_iff_weights K hp hnot]
    constructor
    · intro hh
      let i : Fin (idealPrimeNumber K p) := ⟨0, idealPrimeNumber_pos K hp⟩
      exact (hweights i).symm.trans (hh i)
    · intro hh i
      simpa only [hh] using hweights i
  by_cases hf1 : f = 1
  · have hhd : idealPrimeNumber K p = Module.finrank ℚ K := by simpa only [hf1, mul_one] using hdeg
    simp [idealLocalFirstTerm, hweights, hmem, hf1, hhd]
  · simp [idealLocalFirstTerm, hweights, hmem, hf1]

def idealPrimeLogMajorant (p : Nat.Primes) : ℝ :=
  (2 * Module.finrank ℚ K : ℝ) * (1 / ((p : ℕ) : ℝ) ^ 2) +
    if (p : ℕ) ∈ idealRamifiedPrimes K then (Module.finrank ℚ K : ℝ) else 0

theorem idealPrimeLogMajorant_nonneg (p : Nat.Primes) :
    0 ≤ idealPrimeLogMajorant K p := by
  unfold idealPrimeLogMajorant
  split_ifs <;> positivity

theorem idealPrimeLogMajorant_summable : Summable (idealPrimeLogMajorant K) := by
  have hfin : Summable (fun n : ℕ =>
      if n ∈ idealRamifiedPrimes K then (Module.finrank ℚ K : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := idealRamifiedPrimes K)
    intro n hn
    simp only [if_neg hn]
  exact (summable_prime_inverse_sq.mul_left (2 * Module.finrank ℚ K : ℝ)).add (hfin.subtype _)

theorem idealLocalLog_error_majorant [IsGalois ℚ K] (p : Nat.Primes)
    {s : ℝ} (hs : 1 ≤ s) :
    |idealLocalLog K s p - (Module.finrank ℚ K : ℝ) *
      (if (p : ℕ) ∈ idealCompletelySplitPrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0)| ≤
      idealPrimeLogMajorant K p := by
  by_cases hram : (p : ℕ) ∈ idealRamifiedPrimes K
  · have hnotsplit : (p : ℕ) ∉ idealCompletelySplitPrimes K :=
      fun h => h.2.1 hram
    rw [if_neg hnotsplit, mul_zero, sub_zero,
      abs_of_nonneg (idealLocalLog_nonneg K p.2 hs)]
    apply (idealLocalLog_le_degree K p.2 hs).trans
    simp only [idealPrimeLogMajorant, if_pos hram]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← idealLocalFirstTerm_galois K p.2 hram]
    apply (idealLocalLog_error K p.2 hs).trans
    simp only [idealPrimeLogMajorant, if_neg hram, add_zero]
    exact mul_le_mul_of_nonneg_left (prime_rpow_neg_sq_le p.2 hs) (by positivity)

theorem idealSplitPrimeTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes =>
      if (p : ℕ) ∈ idealCompletelySplitPrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0) := by
  have hh := ((Real.summable_nat_rpow).mpr (by linarith : -s < -1)).subtype
    (fun p : ℕ => p.Prime)
  apply hh.of_nonneg_of_le
  · intro p
    split_ifs <;> positivity
  · intro p
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem idealPrimeLogError_summable [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => idealLocalLog K s p - (Module.finrank ℚ K : ℝ) *
      (if (p : ℕ) ∈ idealCompletelySplitPrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0)) := by
  apply (idealPrimeLogMajorant_summable K).of_norm_bounded
  intro p
  simpa only [Real.norm_eq_abs] using idealLocalLog_error_majorant K p hs.le

theorem idealLocalLog_summable [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => idealLocalLog K s p) := by
  have hh := (idealPrimeLogError_summable K hs).add
    ((idealSplitPrimeTerm_summable K hs).mul_left (Module.finrank ℚ K : ℝ))
  exact hh.congr (fun p => sub_add_cancel _ _)

theorem idealLocalLog_tsum_error [IsGalois ℚ K] {s : ℝ} (hs : 1 < s) :
    |(∑' p : Nat.Primes, idealLocalLog K s p) -
      (Module.finrank ℚ K : ℝ) *
        (∑' p : Nat.Primes, if (p : ℕ) ∈ idealCompletelySplitPrimes K
          then ((p : ℕ) : ℝ) ^ (-s) else 0)| ≤
      ∑' p : Nat.Primes, idealPrimeLogMajorant K p := by
  have hh := tsum_of_norm_bounded
    (f := fun p : Nat.Primes => idealLocalLog K s p - (Module.finrank ℚ K : ℝ) *
      (if (p : ℕ) ∈ idealCompletelySplitPrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0))
    (idealPrimeLogMajorant_summable K).hasSum
    (fun p => (by simpa only [Real.norm_eq_abs] using idealLocalLog_error_majorant K p hs.le))
  rw [(idealLocalLog_summable K hs).tsum_sub
    ((idealSplitPrimeTerm_summable K hs).mul_left (Module.finrank ℚ K : ℝ)),
    tsum_mul_left, Real.norm_eq_abs] at hh
  exact hh

#print axioms idealLocalLog_error_majorant
#print axioms idealLocalLog_summable
#print axioms idealLocalLog_tsum_error

end LambertDigits.Applications.Classical
