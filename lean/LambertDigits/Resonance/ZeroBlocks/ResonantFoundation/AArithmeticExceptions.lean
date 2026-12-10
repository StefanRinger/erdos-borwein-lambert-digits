import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AExceptionalFubini
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ActualPrimeTails

/-!
# Explicit arithmetic bounds for A's hit, core, and small-series exceptions

The only remaining data in these finite estimates are literal prime sums
and a finite divisor-weight majorant.  The latter is constructed for every
allowed profile in SmallHeightWeights; no sieve assertion enters here.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def primeFactorialTail (z X Δ : ℕ) : ℝ :=
  (primeReciprocalSum z X) ^ (Δ + 1) / ((Δ + 1).factorial : ℝ)

theorem primeFactorialTail_nonneg (z X Δ : ℕ) : 0 ≤ primeFactorialTail z X Δ :=
  div_nonneg (pow_nonneg (primeReciprocalSum_nonneg z X) _) (Nat.cast_nonneg _)

set_option maxHeartbeats 1000000 in
theorem actual_hit_overflow_fraction_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hd : ∀ i ∈ I, 0 < d i) (G : ℕ → ℕ)
    (c t r width T z Δ : ℕ) {N J : ℕ} (hN : 0 < N) (hJ : J ≤ N) (ht : 0 < t)
    (hcop : ∀ p ∈ middleWindow z (3 * N), ∀ i ∈ I, Nat.Coprime p (d i))
    (hh : ∀ m ∈ Ioc 0 (3 * N), (smallHeight G c m T : ℝ) ≤ divisorWeight I d w m) :
    dyadicMean N (fun n => if ∃ j ∈ Ioc 0 J,
      Δ < (farFactors (n + j) z).card ∧
      trueHit (t * j) (smallExponent r (n + j) T) r
        (middleFactors (n + j) T z).card (farFactors (n + j) z).card
          width (smallHeight G c (n + j) T) then 1 else 0) ≤
      3 * ((width : ℝ) / t + 1) * (1 + divisorWeightMass I d w) *
        primeFactorialTail z (3 * N) Δ := by
  have hr := trueHit_bad_count_le_weight (Ioc 0 J)
    (fun j hj => (mem_Ioc.mp hj).2.trans hJ) t r width ht
    (fun m => smallExponent r m T) (fun m => (middleFactors m T z).card)
    (fun m => (farFactors m z).card) (fun m => smallHeight G c m T)
    (fun m => Δ < (farFactors m z).card) (divisorWeight I d w) hh
  have hp := weighted_farFactors_tail_le I d w hw hd z (3 * N) Δ hcop
  have hC : 0 ≤ (width : ℝ) / t + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp hC
  simp only [dyadicMean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ hN0).mpr
  calc
    _ ≤ ((width : ℝ) / t + 1) *
        (∑ m ∈ (Ioc 0 (3 * N)).filter (fun m => Δ < (farFactors m z).card),
          (1 + divisorWeight I d w m)) := by
            convert! hr using 1
            · apply congrArg Nat.cast
              apply congrArg Finset.card
              ext n
              simp only [mem_filter]
            · apply congrArg (fun x : ℝ => ((width : ℝ) / t + 1) * x)
              apply sum_congr
              · ext m
                simp only [mem_filter]
              · intro m hm
                rfl
    _ ≤ ((width : ℝ) / t + 1) *
        ((3 * N : ℕ) * (1 + divisorWeightMass I d w) *
          (primeReciprocalSum z (3 * N)) ^ (Δ + 1) / ((Δ + 1).factorial : ℝ)) := by
            convert! hmul using 1
    _ = _ := by
      unfold primeFactorialTail
      push_cast
      ring

theorem actual_core_overflow_fraction_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hd : ∀ i ∈ I, 0 < d i) (G : ℕ → ℕ)
    (c t r width T z Δ : ℕ) {N J : ℕ} (hN : 0 < N) (hJ : J ≤ N) (ht : 0 < t)
    (hcop : ∀ p ∈ middleWindow T z, ∀ i ∈ I, Nat.Coprime p (d i))
    (hh : ∀ m ∈ Ioc 0 (3 * N), (smallHeight G c m T : ℝ) ≤ divisorWeight I d w m)
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    dyadicMean N (fun n => if ∃ j ∈ Ioc 0 J,
      cut < (primeProduct (middleFactors (n + j) T z) : ℝ) ∧
      bufferedHit (t * j) (smallExponent r (n + j) T) r
        (middleFactors (n + j) T z).card width (smallHeight G c (n + j) T) Δ
      then 1 else 0) ≤
      3 * (((width + r * Δ : ℕ) : ℝ) / t + 1) * (1 + divisorWeightMass I d w) *
        Real.exp (primeRankinExponent T z η cut) := by
  have hr := bufferedHit_bad_count_le_weight (Ioc 0 J)
    (fun j hj => (mem_Ioc.mp hj).2.trans hJ) t r width Δ ht
    (fun m => smallExponent r m T) (fun m => (middleFactors m T z).card)
    (fun m => smallHeight G c m T)
    (fun m => cut < (primeProduct (middleFactors m T z) : ℝ)) (divisorWeight I d w) hh
  have hp := weighted_middleFactors_tail_le I d w hw hd T z
    (show 0 < 3 * N by omega) hcop hη hcut
  have hC : 0 ≤ ((width + r * Δ : ℕ) : ℝ) / t + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp hC
  have hb := hr.trans hmul
  simp only [dyadicMean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_div_of_nonneg_right hb hN0.le).trans_eq
  push_cast
  field_simp <;> ring

theorem actual_small_bad_count_le (T z Δ : ℕ) {X : ℕ} (hX : 0 < X)
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    (((Ioc 0 X).filter (fun m => ¬((farFactors m z).card ≤ Δ ∧
      (primeProduct (middleFactors m T z) : ℝ) ≤ cut))).card : ℝ) ≤
        (X : ℝ) * (primeFactorialTail z X Δ + Real.exp (primeRankinExponent T z η cut)) := by
  have heq : (Ioc 0 X).filter (fun m => ¬((farFactors m z).card ≤ Δ ∧
      (primeProduct (middleFactors m T z) : ℝ) ≤ cut)) =
      (Ioc 0 X).filter (fun m => Δ < (farFactors m z).card) ∪
        (Ioc 0 X).filter (fun m => cut < (primeProduct (middleFactors m T z) : ℝ)) := by
    ext m
    simp only [mem_filter, mem_union, not_and_or, not_le]
    tauto
  rw [heq]
  have hc : (((Ioc 0 X).filter (fun m => Δ < (farFactors m z).card) ∪
        (Ioc 0 X).filter (fun m => cut < (primeProduct (middleFactors m T z) : ℝ))).card : ℝ) ≤
      (((Ioc 0 X).filter (fun m => Δ < (farFactors m z).card)).card : ℝ) +
        (((Ioc 0 X).filter (fun m => cut < (primeProduct (middleFactors m T z) : ℝ))).card : ℝ) := by
    exact_mod_cast card_union_le _ _
  have hf := farFactors_tail_count_le z X Δ
  have hk := middleFactors_tail_count_le T z hX hη hcut
  unfold primeFactorialTail
  exact (hc.trans (add_le_add hf hk)).trans_eq (by ring)

noncomputable def actualSmallBadSum (G : ℕ → ℕ)
    (c t r width Δ J T z : ℕ) (cut : ℝ) (n : ℕ) : ℝ :=
  aSmallBadSum c t r width Δ cut
    (fun j => smallRemainder G (n + j) T) (fun j => smallExponent r (n + j) T)
    (fun j => smallHeight G c (n + j) T) (fun j => (farFactors (n + j) z).card)
    (fun j => middleFactors (n + j) T z) J

theorem actual_small_bad_mean_le (G : ℕ → ℕ) (c t r width Δ T z : ℕ)
    {N J : ℕ} (hN : 0 < N) (hJ : J ≤ N) (hc : 2 ≤ c) (ht : 0 < t)
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    dyadicMean N (actualSmallBadSum G c t r width Δ J T z cut) ≤
      3 / (c : ℝ) ^ width *
        (primeFactorialTail z (3 * N) Δ + Real.exp (primeRankinExponent T z η cut)) := by
  have hr := small_bad_sum_reversal hJ c t r width Δ cut hc ht
    (fun m => smallRemainder G m T) (fun m => smallExponent r m T)
    (fun m => smallHeight G c m T) (fun m => (farFactors m z).card)
    (fun m => middleFactors m T z)
    (fun m hm => smallRemainder_le_height G (by omega : 1 < c) m T)
  have hb := actual_small_bad_count_le T z Δ (show 0 < 3 * N by omega) hη hcut
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := hr.trans (div_le_div_of_nonneg_right hb (pow_nonneg hc0.le width))
  unfold dyadicMean actualSmallBadSum
  apply (div_le_div_of_nonneg_right hsum hN0.le).trans_eq
  push_cast
  field_simp <;> ring

theorem dyadic_markov (N : ℕ) (x : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (hx : ∀ n ∈ Ioc N (2 * N), 0 ≤ x n) :
    dyadicMean N (fun n => if a ≤ x n then 1 else 0) ≤ dyadicMean N x / a := by
  have hh := finite_markov_power (Ioc N (2 * N)) (fun _n => (1 : ℝ)) x 1
    (fun n hn => by norm_num) hx ha
  simp only [sum_const, nsmul_eq_mul, mul_one, pow_one, one_mul] at hh
  rw [dyadicMean_indicator]
  apply (div_le_div_of_nonneg_right hh (Nat.cast_nonneg N : (0 : ℝ) ≤ N)).trans_eq
  unfold dyadicMean
  ring

theorem actual_small_bad_mass_le (G : ℕ → ℕ) (c t r L L₀ Δ T z : ℕ)
    {N J : ℕ} (hN : 0 < N) (hJ : J ≤ N) (hc : 2 ≤ c) (ht : 0 < t)
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    dyadicMean N (fun n => if 1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) ≤
      actualSmallBadSum G c t r (t * (L + L₀)) Δ J T z cut n then 1 else 0) ≤
      12 / (c : ℝ) ^ (t * L₀) *
        (primeFactorialTail z (3 * N) Δ + Real.exp (primeRankinExponent T z η cut)) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hB0 : (0 : ℝ) < ((c ^ t : ℕ) : ℝ) := by positivity
  have hthreshold : (0 : ℝ) < 1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) := by positivity
  have hm := dyadic_markov N (actualSmallBadSum G c t r (t * (L + L₀)) Δ J T z cut)
    hthreshold (fun n hn => aSmallBadSum_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
  have hb := actual_small_bad_mean_le G c t r (t * (L + L₀)) Δ T z hN hJ hc ht hη hcut
  apply (hm.trans (div_le_div_of_nonneg_right hb hthreshold.le)).trans_eq
  rw [Nat.cast_pow, Nat.mul_add, pow_add, ← pow_mul]
  field_simp <;> ring

end LambertDigits.Digits.Foundation.Resonant
