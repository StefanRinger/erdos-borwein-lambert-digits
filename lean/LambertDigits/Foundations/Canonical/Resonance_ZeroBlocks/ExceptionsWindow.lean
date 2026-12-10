import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.WeightedRemainderHeight
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AExceptionalFubini
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedPrimeTails
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.WeightedRankin

/-! # Two actual shifted exceptional-window counts

The sharp column bounds are used before the divisor-weight estimate.
The actual height satisfies h <= 1 + W, giving a window factor width/t+2
without replacing the height mean by a second copy of its constant part.
The intrinsic bad conditions are prime-count or prime-core exceedances.
These are finite arithmetic counts, not the complete Section exceptions.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace LambertDigits.Resonance.ZeroBlocks
namespace MStarData
open LambertDigits.Digits.Foundation.Resonant

theorem trueHit_prime_overflow_count_le {a c N : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) (w : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPw : ∀ p ∈ P, w < p)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (t r width q : ℕ) (ht : 0 < t) (E K F : ℕ → ℕ) :
    (((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J,
      q ≤ (P.filter (fun p => p ∣ n + j)).card ∧
        trueHit (t * j) (E (n + j)) r (K (n + j)) (F (n + j))
          width (d.residueHeight c w (n + j)))).card : ℝ) ≤
      ((width : ℝ) / t + 2) * (3 * N : ℕ) * d.residueHeightMeanBound c *
        (∑ p ∈ P, (1 : ℝ) / p) ^ q / (q.factorial : ℝ) := by
  let W : ℕ → ℝ := WeightedHeight.weight d c w (3 * N + 3)
  let Bad : ℕ → Prop := fun m => q ≤ (P.filter (fun p => p ∣ m)).card
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hA : 0 ≤ (width : ℝ) / t := by positivity
  have hW0 (m : ℕ) : 0 ≤ W m := by
    unfold W WeightedHeight.weight
    exact divisorWeight_nonneg _ _ _
      (fun i _ => WeightedHeight.coefficient_nonneg d hc i) m
  have hcol (m : ℕ) (hm : m ∈ Ioc 0 (3 * N)) :
      ((width + d.residueHeight c w m : ℕ) : ℝ) / t + 1 ≤
        ((width : ℝ) / t + 2) * (1 + W m) := by
    have hh := WeightedHeight.residueHeight_le_weight d hc w hm
    change (d.residueHeight c w m : ℝ) ≤ 1 + W m at hh
    have hdiv := div_le_self (Nat.cast_nonneg (d.residueHeight c w m)) ht1
    rw [Nat.cast_add, add_div]
    nlinarith [hW0 m, mul_nonneg hA (hW0 m)]
  have hmass : 1 + WeightedHeight.mass d c w (3 * N + 3) ≤
      d.residueHeightMeanBound c := by
    have h := WeightedHeight.mass_le d hc w (3 * N + 3)
    linarith
  have hraw := weighted_prime_overflow_le
    (WeightedHeight.indices d w (3 * N + 3)) WeightedHeight.divisor
    (WeightedHeight.coefficient d c)
    (fun i _ => WeightedHeight.coefficient_nonneg d hc i)
    (fun i hi => WeightedHeight.divisor_pos d hi) P hP
    (fun p hp i hi => WeightedHeight.divisor_coprime d hS (hP p hp) (hPw p hp) hi)
    (3 * N) q
  have hsum : (∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + W m)) ≤
      (3 * N : ℕ) * d.residueHeightMeanBound c *
        (∑ p ∈ P, (1 : ℝ) / p) ^ q / (q.factorial : ℝ) := by
    have hsum0 : 0 ≤ ∑ p ∈ P, (1 : ℝ) / p := sum_nonneg (fun p _ => by positivity)
    calc
      _ ≤ (3 * N : ℕ) * (1 + WeightedHeight.mass d c w (3 * N + 3)) *
          (∑ p ∈ P, (1 : ℝ) / p) ^ q / (q.factorial : ℝ) := by
        simpa only [Bad, W, WeightedHeight.weight, WeightedHeight.mass] using hraw
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (3 * N)))
          (pow_nonneg hsum0 q)) (Nat.cast_nonneg q.factorial)
  have hcount := trueHit_bad_count_le J hJ t r width ht E K F
    (d.residueHeight c w) Bad
  calc
    _ ≤ ∑ m ∈ (Ioc 0 (3 * N)).filter Bad,
        (((width + d.residueHeight c w m : ℕ) : ℝ) / t + 1) := by
      simpa only [Bad] using hcount
    _ ≤ ∑ m ∈ (Ioc 0 (3 * N)).filter Bad,
        (((width : ℝ) / t + 2) * (1 + W m)) :=
      sum_le_sum (fun m hm => hcol m (mem_filter.mp hm).1)
    _ = ((width : ℝ) / t + 2) *
        ∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + W m) := by rw [mul_sum]
    _ ≤ ((width : ℝ) / t + 2) *
        ((3 * N : ℕ) * d.residueHeightMeanBound c *
          (∑ p ∈ P, (1 : ℝ) / p) ^ q / (q.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem bufferedHit_core_tail_count_le {a c N : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) (hN : 0 < N) (w : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPw : ∀ p ∈ P, w < p)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (t r width Δ : ℕ) (ht : 0 < t) (E K : ℕ → ℕ)
    {η D : ℝ} (hη : 0 ≤ η) (hD : 0 < D) :
    (((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J,
      D < (primeProduct (P.filter (fun p => p ∣ n + j)) : ℝ) ∧
        bufferedHit (t * j) (E (n + j)) r (K (n + j)) width
          (d.residueHeight c w (n + j)) Δ)).card : ℝ) ≤
      (((width + r * Δ : ℕ) : ℝ) / t + 2) * (3 * N : ℕ) *
        d.residueHeightMeanBound c *
          Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D) := by
  let W : ℕ → ℝ := WeightedHeight.weight d c w (3 * N + 3)
  let Bad : ℕ → Prop := fun m => D < (primeProduct (P.filter (fun p => p ∣ m)) : ℝ)
  let R : ℝ := (∑ p ∈ P, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log D
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hA : 0 ≤ ((width + r * Δ : ℕ) : ℝ) / t := by positivity
  have hW0 (m : ℕ) : 0 ≤ W m := by
    unfold W WeightedHeight.weight
    exact divisorWeight_nonneg _ _ _
      (fun i _ => WeightedHeight.coefficient_nonneg d hc i) m
  have hcol (m : ℕ) (hm : m ∈ Ioc 0 (3 * N)) :
      ((width + d.residueHeight c w m + r * Δ : ℕ) : ℝ) / t + 1 ≤
        (((width + r * Δ : ℕ) : ℝ) / t + 2) * (1 + W m) := by
    have hh := WeightedHeight.residueHeight_le_weight d hc w hm
    change (d.residueHeight c w m : ℝ) ≤ 1 + W m at hh
    have hdiv := div_le_self (Nat.cast_nonneg (d.residueHeight c w m)) ht1
    have hnum : ((width + d.residueHeight c w m + r * Δ : ℕ) : ℝ) / t + 1 =
        ((width + r * Δ : ℕ) : ℝ) / t + (d.residueHeight c w m : ℝ) / t + 1 := by
      simp only [Nat.cast_add, Nat.cast_mul]
      ring
    rw [hnum]
    nlinarith [hW0 m, mul_nonneg hA (hW0 m)]
  have hmass : 1 + WeightedHeight.mass d c w (3 * N + 3) ≤
      d.residueHeightMeanBound c := by
    have h := WeightedHeight.mass_le d hc w (3 * N + 3)
    linarith
  have hX : 0 < 3 * N := by omega
  have hXr : (0 : ℝ) < (3 * N : ℕ) := by exact_mod_cast hX
  have hraw := weighted_core_tail_fraction_le_exp
    (WeightedHeight.indices d w (3 * N + 3)) WeightedHeight.divisor
    (WeightedHeight.coefficient d c)
    (fun i _ => WeightedHeight.coefficient_nonneg d hc i)
    (fun i hi => WeightedHeight.divisor_pos d hi) P hP
    (fun p hp i hi => WeightedHeight.divisor_coprime d hS (hP p hp) (hPw p hp) hi)
    hη hD hX
  have hraw' : (∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + W m)) / (3 * N : ℕ) ≤
      (1 + WeightedHeight.mass d c w (3 * N + 3)) * Real.exp R := by
    simpa only [Bad, W, R, WeightedHeight.weight, WeightedHeight.mass] using hraw
  have hsum : (∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + W m)) ≤
      (3 * N : ℕ) * d.residueHeightMeanBound c * Real.exp R := by
    calc
      _ ≤ ((1 + WeightedHeight.mass d c w (3 * N + 3)) * Real.exp R) *
          (3 * N : ℕ) := (div_le_iff₀ hXr).mp hraw'
      _ ≤ (d.residueHeightMeanBound c * Real.exp R) * (3 * N : ℕ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmass (Real.exp_pos R).le) hXr.le
      _ = _ := by ring
  have hcount := bufferedHit_bad_count_le J hJ t r width Δ ht E K
    (d.residueHeight c w) Bad
  calc
    _ ≤ ∑ m ∈ (Ioc 0 (3 * N)).filter Bad,
        (((width + d.residueHeight c w m + r * Δ : ℕ) : ℝ) / t + 1) := hcount
    _ ≤ ∑ m ∈ (Ioc 0 (3 * N)).filter Bad,
        ((((width + r * Δ : ℕ) : ℝ) / t + 2) * (1 + W m)) :=
      sum_le_sum (fun m hm => hcol m (mem_filter.mp hm).1)
    _ = (((width + r * Δ : ℕ) : ℝ) / t + 2) *
        ∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + W m) := by rw [mul_sum]
    _ ≤ (((width + r * Δ : ℕ) : ℝ) / t + 2) *
        ((3 * N : ℕ) * d.residueHeightMeanBound c * Real.exp R) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp only [R]; ring

end MStarData
end LambertDigits.Resonance.ZeroBlocks

#check @LambertDigits.Resonance.ZeroBlocks.MStarData.trueHit_prime_overflow_count_le
#check @LambertDigits.Resonance.ZeroBlocks.MStarData.bufferedHit_core_tail_count_le
#print axioms LambertDigits.Resonance.ZeroBlocks.MStarData.trueHit_prime_overflow_count_le
#print axioms LambertDigits.Resonance.ZeroBlocks.MStarData.bufferedHit_core_tail_count_le
