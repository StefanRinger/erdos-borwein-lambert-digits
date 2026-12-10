import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ProfileFarTail
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage

/-!
# Actual profile tails at a shrinking word threshold

The threshold is literally half of one length-L word cell. The finite
fractional-moment estimate is applied at that threshold, rather than
substituting a varying threshold into a fixed-threshold limit theorem.
For every dyadic source scale K <= 2M the logarithm is bounded uniformly.
The factor B^(eta*L) cancels against the actual cutoff denominator, with
the necessary visible hypothesis L <= J. No tail probability is an input.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def halfWordThreshold (B L : ℕ) : ℝ := 1/(2*(B : ℝ)^L)

def profileWordTailConstant (C η : ℝ) (B : ℕ) : ℝ :=
  3*exp (9*C^η)*polynomialGeometricConstant ((B : ℝ)^η) 2*(2 : ℝ)^η

def profileWordTailFactor (b : ℝ) (M L J : ℕ) : ℝ :=
  (1+log ((4*M+1 : ℕ) : ℝ))*((J+2 : ℕ) : ℝ)^2/b^(J-L)

theorem halfWordThreshold_pos {B : ℕ} (hB : 0 < B) (L : ℕ) :
    0 < halfWordThreshold B L := by
  unfold halfWordThreshold
  positivity

theorem halfWordThreshold_lt_wordCell {B : ℕ} (hB : 0 < B) (L : ℕ) :
    halfWordThreshold B L < 1/(B : ℝ)^L := by
  have hp : (0 : ℝ) < (B : ℝ)^L := pow_pos (by exact_mod_cast hB) _
  unfold halfWordThreshold
  apply one_div_lt_one_div_of_lt hp
  linarith

theorem halfWordThreshold_rpow {B : ℕ} (_hB : 0 < B) (L : ℕ) (η : ℝ) :
    (halfWordThreshold B L)^η =
      1/((2 : ℝ)^η*(((B : ℝ)^η)^L)) := by
  have he : halfWordThreshold B L = (1/2 : ℝ)/(B : ℝ)^L := by
    unfold halfWordThreshold
    ring
  rw [he, div_nat_pow_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (Nat.cast_nonneg B) L,
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2),
    Real.one_rpow]
  ring

theorem profileWordTailConstant_nonneg (C η : ℝ) (B : ℕ) :
    0 ≤ profileWordTailConstant C η B := by
  have hg := polynomialGeometricConstant_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg B) η) 2
  unfold profileWordTailConstant
  positivity

theorem profileWordTailFactor_nonneg {b : ℝ} (hb : 0 ≤ b) (M L J : ℕ) :
    0 ≤ profileWordTailFactor b M L J := by
  have hlog : 0 ≤ log ((4*M+1 : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ 4*M+1 by omega))
  unfold profileWordTailFactor
  positivity

/-- Exact cancellation at the actual shrinking threshold. Natural
subtraction is used only after L <= J has been established. -/
theorem profileWordTail_halfThreshold_identity {B L J : ℕ}
    (hB : 0 < B) (hLJ : L ≤ J) (C η : ℝ) (M : ℕ) :
    (3*exp (9*C^η)*(1+log ((4*M+1 : ℕ) : ℝ))*
        ((J+2 : ℕ) : ℝ)^2/(((B : ℝ)^η)^J)*
          polynomialGeometricConstant ((B : ℝ)^η) 2)/(halfWordThreshold B L)^η =
      profileWordTailConstant C η B * profileWordTailFactor ((B : ℝ)^η) M L J := by
  have hb : (0 : ℝ) < (B : ℝ)^η :=
    Real.rpow_pos_of_pos (by exact_mod_cast hB) η
  have ht : (0 : ℝ) < (2 : ℝ)^η := Real.rpow_pos_of_pos (by norm_num) η
  have hpow : ((B : ℝ)^η)^J = ((B : ℝ)^η)^L*((B : ℝ)^η)^(J-L) := by
    rw [← pow_add, Nat.add_sub_of_le hLJ]
  rw [halfWordThreshold_rpow hB L η, hpow]
  unfold profileWordTailConstant profileWordTailFactor
  field_simp

/-- A literal dyadic bad-event probability, uniformly for all K <= 2M.
All profile moments and the fractional Markov step are derived internally. -/
theorem profile_farTail_word_threshold_dyadic_le
    (G : ℕ → ℕ) (hG0 : G 0 = 1)
    {η C A : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG1 : (G 1 : ℝ)^η ≤ 2) (hsmallA : A^η ≤ 3/2)
    (hgrowth : ∀ v, 2 ≤ v → (G v : ℝ) ≤ C*A^v)
    {B M K L J : ℕ} (hB : 2 ≤ B) (hK : 0 < K) (hKM : K ≤ 2*M)
    (hLJ : L ≤ J) :
    Resonant.dyadicMean K (fun n =>
      if halfWordThreshold B L < aSeriesFarTail (profileProduct G) B n J then 1 else 0) ≤
      profileWordTailConstant C η B * profileWordTailFactor ((B : ℝ)^η) M L J := by
  have hB0 : 0 < B := by omega
  have hδ := halfWordThreshold_pos hB0 L
  have hbound := profile_farTail_exception_fraction_le G hG0 hη hη1 hC hA hG1
    hsmallA hgrowth hB hK hδ J
  rw [dyadicMean_indicator]
  apply hbound.trans
  rw [← profileWordTail_halfThreshold_identity hB0 hLJ C η M]
  have hlog : log ((2*K+1 : ℕ) : ℝ) ≤ log ((4*M+1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (by omega : 2*K+1 ≤ 4*M+1)
  have hb : 0 ≤ (B : ℝ)^η := Real.rpow_nonneg (Nat.cast_nonneg B) η
  have hp := polynomialGeometricConstant_nonneg hb 2
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hδ.le η)
  apply mul_le_mul_of_nonneg_right _ hp
  apply div_le_div_of_nonneg_right _ (pow_nonneg hb J)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hlog) (by positivity)

end
end LambertDigits.Digits.Foundation.EntropyTransfer
