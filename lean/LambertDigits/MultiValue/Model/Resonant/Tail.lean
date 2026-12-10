import LambertDigits.MultiValue.Model.Moments
import LambertDigits.Normality.Divergence.ActiveTail
import LambertDigits.Normality.Divergence.WeightedMarkov
import LambertDigits.Normality.Divergence.ZeroScales
import LambertDigits.Resonance.ZeroBlocks.MStarTailFoundations

/-! # The actual absolute resonant tail on a uniform dyadic sample -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Normality.Divergence

/-- The existing absolute
remainder equals the general tail kernel with outer exponent zero.
-/
theorem scaledForwardTail_zero_eq_absolute {rank B : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (n H : ℕ) :
    scaledForwardTail g (B : ℝ) n 0 H = LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n H := by
  obtain ⟨C, _hC, hbound⟩ := LambertDigits.MultiValue.Model.activeMomentPointwiseBound d hg
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  let F : ℕ → ℝ := fun j => |(g (n + j + 1) : ℝ)| / (B : ℝ) ^ (j + 1)
  have hF0 : ∀ j, 0 ≤ F j := fun j =>
    div_nonneg (abs_nonneg _) (pow_nonneg hB0 _)
  have hFp : Summable (fun j => F j ^ d.tailExponent) :=
    summable_fractional_shifted_linear hB1 d.tailExponent_pos hbound n
  have hF : Summable F := LambertDigits.Digits.Foundation.Resonant.summable_of_summable_fractional F hF0
    d.tailExponent_pos d.tailExponent_le_one hFp
  simp only [scaledForwardTail, pow_zero, one_mul, Nat.zero_add]
  rw [natTail_eq_shift hF]
  unfold LambertDigits.Resonance.ZeroBlocks.absoluteFarTail
  apply tsum_congr
  intro q
  simp only [F, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- The actual fractional moment
of the absolute far tail on every positive dyadic scale.
-/
theorem zeroTailMomentBound {rank B : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ N H : ℕ, 0 < N →
      (1 / (N : ℝ)) *
        (∑ n ∈ Ioc N (2 * N), (LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n H) ^ d.tailExponent) ≤
      C * Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2) *
        (((B : ℝ) ^ d.tailExponent)⁻¹) ^ (H + 1) /
          (1 - ((B : ℝ) ^ d.tailExponent)⁻¹) +
        fractionalForwardError (B : ℝ) d.tailExponent T (2 * N) := by
  obtain ⟨C, T, hC, hT, htail⟩ := LambertDigits.MultiValue.Model.activeForwardTailBound d hg
  refine ⟨C, T, hC, hT, ?_⟩
  intro N H hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hcard : (Ioc N (2 * N)).card = N := by simp; omega
  have hsum : (∑ _n ∈ Ioc N (2 * N), 1 / (N : ℝ)) ≤ 1 := by
    simp only [sum_const, nsmul_eq_mul, hcard]
    exact le_of_eq (by field_simp)
  have h := htail (Ioc N (2 * N)) (fun _ => 1 / (N : ℝ))
    (fun n => n) 1 (2 * N) 0 H (N : ℝ) (B : ℝ)
    (by exact_mod_cast hN) hB1 (by push_cast; rfl)
    (fun _ _ => by positivity) hsum
    (fun _ _ => by exact div_le_div_of_nonneg_right (by norm_num) hNr.le)
    (fun n hn => (mem_Ioc.mp hn).2)
    (fun n => by
      apply card_le_one.mpr
      intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    (by omega)
  simp only [Nat.cast_one, mul_one, scaledForwardTail_zero_eq_absolute d hB hg,
    ← mul_sum] at h
  exact h

/-- Fractional Markov for the
literal absolute-tail exception with the actual dyadic denominator.
-/
theorem zeroTailFrequency_le_moment {rank B : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    (g : ℕ → ℤ) (N H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (fun n => δ ≤ LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n H) N ≤
      ((1 / (N : ℝ)) *
        (∑ n ∈ Ioc N (2 * N), (LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n H) ^ d.tailExponent)) /
        δ ^ d.tailExponent := by
  have h := weighted_fractionalMarkov_le (Ioc N (2 * N))
    (fun _ => 1 / (N : ℝ)) (fun n => LambertDigits.Resonance.ZeroBlocks.absoluteFarTail B g n H)
    (fun _ _ => by positivity)
    (fun n _ => LambertDigits.Resonance.ZeroBlocks.absoluteFarTail_nonneg B g n H) d.tailExponent_pos hδ
  simpa only [LambertDigits.Resonance.ZeroBlocks.dyadicFrequency, sum_const, nsmul_eq_mul,
    ← mul_sum, div_eq_mul_inv, mul_one, mul_comm] using h

#print axioms scaledForwardTail_zero_eq_absolute
#print axioms zeroTailMomentBound
#print axioms zeroTailFrequency_le_moment

end LambertDigits.MultiValue.Model.Resonant
