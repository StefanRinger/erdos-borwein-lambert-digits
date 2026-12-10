import LambertDigits.Resonance.WeightedDivisors
import LambertDigits.Digits.Foundation.BinaryObstruction.Series
import LambertDigits.Applications.Classical.RealLambertTransformation

/-! # Positive-index Lambert series and prime subseries -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators
namespace LambertDigits.Resonance.WeightedLambert

open LambertDigits.Resonance.Lattice ZeroBlocks Digits.Foundation.BinaryObstruction

/-- The positive-index Lambert series of a natural-valued weight. -/
def weighted (B : ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ+, (w (n : ℕ) : ℝ) / ((B : ℝ) ^ (n : ℕ) - 1)

/-- A prime subseries of the ordinary Lambert values. -/
def primeSum (B : ℕ) (Q : Set ℕ) : ℝ :=
  ∑' p : Q, erdosBorwein (B ^ (p : ℕ))

private theorem summableWeighted {B : ℕ} (hB : 2 ≤ B)
    {w : ℕ → ℕ} (hw : ∀ n, w n ≤ n) :
    Summable (fun n : ℕ => (w n : ℝ) / ((B : ℝ) ^ n - 1)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  apply Applications.Classical.summable_real_lambert_of_polynomial_bound
    (C := 1) (e := 1) hb zero_le_one
  intro n _
  simpa only [one_mul, pow_one] using (Nat.cast_le (α := ℝ)).mpr (hw n)

/-- The Lambert expansion is an equality of actual convergent series. -/
theorem doubled_weighted {B : ℕ} (hB : 2 ≤ B)
    {w : ℕ → ℕ} (hw : ∀ n, w n ≤ n) :
    2 * weighted B w = seriesValue B (coefficient w) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  unfold weighted seriesValue
  rw [tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ => (w n : ℝ) /
        ((B : ℝ) ^ n - 1)) (by simp),
    Applications.Classical.real_lambert_eq_divisor_series hb (summableWeighted hB hw),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ => (coefficient w n : ℝ) / (B : ℝ) ^ n), ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [coefficient, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_div_assoc]

private def contribution (B : ℕ) (Q : Set ℕ) (n p : ℕ) : ℝ :=
  if p ∈ (n+1).primeFactors.filter (fun p => p ∈ Q) then
    1 / ((B : ℝ) ^ (n+1) - 1) else 0

private theorem rowSum (B : ℕ) (Q : Set ℕ) (n : ℕ) :
    (∑' p : ℕ, contribution B Q n p) =
      (distinctCount Q (n + 1) : ℝ) / ((B : ℝ) ^ (n + 1) - 1) := by
  rw [tsum_eq_sum (s := (n+1).primeFactors.filter (fun p => p ∈ Q))
    (fun p hp => by simp [contribution, hp])]
  calc
    _ = ∑ _p ∈ (n+1).primeFactors.filter (fun p => p ∈ Q),
        1 / ((B : ℝ) ^ (n+1) - 1) := by
      exact sum_congr rfl fun p hp => ite_eq_left hp
    _ = _ := by simp [distinctCount, nsmul_eq_mul, div_eq_mul_inv]

private theorem columnSum (B : ℕ) (Q : Set ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) (p : ℕ) :
    (∑' n : ℕ, contribution B Q n p) =
      Q.indicator (fun p : ℕ => erdosBorwein (B ^ p)) p := by
  by_cases hp : p ∈ Q
  · rw [Set.indicator_of_mem hp]
    have hp₀ := (hQ p hp).pos
    have hs : Function.support (fun n => contribution B Q n p) ⊆ Set.range (Averages.multipleIndex p) := by
      intro n hnz
      by_contra hn
      apply hnz
      have hd : ¬ p ∣ n+1 := by rwa [← Averages.mem_range_multipleIndex hp₀]
      simp [contribution, Nat.mem_primeFactors, hd]
    rw [← (Averages.multipleIndex_injective hp₀).tsum_eq hs]
    unfold erdosBorwein
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => 1 / (((B ^ p : ℕ) : ℝ) ^ n - 1))]
    apply tsum_congr
    intro k
    have hne : p * (k + 1) ≠ 0 := (Nat.mul_pos hp₀ (Nat.succ_pos k)).ne'
    have hmem : p ∈ (p * (k+1)).primeFactors.filter (fun p => p ∈ Q) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hQ p hp, dvd_mul_right p (k+1), hne⟩, hp⟩
    rw [contribution, Averages.multipleIndex_add_one hp₀, ite_eq_left hmem, Nat.cast_pow, pow_mul]
  · simp [contribution, hp]

private theorem summableContributions {B : ℕ} (hB : 2 ≤ B) (Q : Set ℕ) :
    Summable (Function.uncurry (contribution B Q)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hnn (v : ℕ × ℕ) : 0 ≤ contribution B Q v.1 v.2 := by
    have hd := sub_pos.mpr (one_lt_pow₀ hb (Nat.succ_ne_zero v.1))
    unfold contribution
    split_ifs <;> positivity
  apply (summable_prod_of_nonneg hnn).mpr
  constructor
  · intro n
    apply summable_of_ne_finset_zero (s := (n + 1).primeFactors.filter (fun p => p ∈ Q))
    intro p hp
    simp [contribution, hp]
  · exact ((summable_nat_add_iff 1).mpr
      (summableWeighted hB (distinctCount_le_self Q))).congr (fun n => (rowSum B Q n).symm)

/-- Reordering the summable double series groups the terms by prime. -/
theorem weighted_distinctCount_eq_primeSum {B : ℕ} (hB : 2 ≤ B)
    (Q : Set ℕ) (hQ : ∀ p ∈ Q, Nat.Prime p) :
    weighted B (distinctCount Q) = primeSum B Q := by
  unfold weighted primeSum
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
    (distinctCount Q n : ℝ) / ((B : ℝ) ^ n - 1)),
    _root_.tsum_subtype Q (fun p : ℕ => erdosBorwein (B ^ p))]
  calc
    _ = ∑' n : ℕ, ∑' p : ℕ, contribution B Q n p :=
      tsum_congr fun n => (rowSum B Q n).symm
    _ = ∑' p : ℕ, ∑' n : ℕ, contribution B Q n p :=
      (summableContributions hB Q).tsum_comm.symm
    _ = _ := tsum_congr (columnSum B Q hQ)

theorem weighted_cardDistinctFactors_eq_primeSum {B : ℕ} (hB : 2 ≤ B) :
    weighted B ArithmeticFunction.cardDistinctFactors = primeSum B {p : ℕ | p.Prime} := by
  rw [← distinctCount_all]
  exact weighted_distinctCount_eq_primeSum hB _ (fun _ hp => hp)

end LambertDigits.Resonance.WeightedLambert
