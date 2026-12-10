import LambertDigits.Normality.Divergence.ZeroHeightBounds

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem ordinary_cappedRestExponent_le {a : ℕ} (d : MStarDataDiv a)
    (w b : ℕ) :
    (∑ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) b),
        cappedValuation p (supportExponent w p) b) ≤
      LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b := by
  rw [LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight_eq_sum]
  unfold LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeated
  rw [smallPrimeWindow_eq_primesLE]
  simp only [← cappedValuation_eq_alt]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpbase, hv⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_sdiff.mp hpbase).1, hv⟩
  · intro p hp hnot
    exact Nat.zero_le _

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_cappedRestExponent_le {a : ℕ} (d : MStarDataDiv a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) :
    (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), (d.cappedRestExponent w b : ℝ)) ≤
      (∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) + 3 := by
  have hpoint (b : ℕ) : (d.cappedRestExponent w b : ℝ) ≤
      (∑ p ∈ d.S₀, (cappedValuation p (supportExponent w p) b : ℝ)) +
        (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ) := by
    unfold cappedRestExponent
    push_cast
    exact add_le_add le_rfl (by exact_mod_cast ordinary_cappedRestExponent_le d w b)
  have hsmall : (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w),
        (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ)) ≤ 3 := by
    apply (LambertDigits.Digits.Foundation.Resonant.mean_cappedSmallRepeatedWeight_le
      (supportModulus_pos w) (supportModulus_smallPrimeModulus w)).trans
    have hs := LambertDigits.Digits.Foundation.Resonant.sum_smallPrime_inv_sq_le_three_quarters w
    nlinarith
  calc
    _ ≤ (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w),
          ((∑ p ∈ d.S₀, (cappedValuation p (supportExponent w p) b : ℝ)) +
            (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun b hb => hpoint b)) (by positivity)
    _ = (∑ p ∈ d.S₀, (1 / (supportModulus w : ℝ)) *
          (∑ b ∈ range (supportModulus w), (cappedValuation p (supportExponent w p) b : ℝ))) +
        (1 / (supportModulus w : ℝ)) *
          (∑ b ∈ range (supportModulus w),
            (LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b : ℝ)) := by
      rw [sum_add_distrib, mul_add, sum_comm, mul_sum]
    _ ≤ _ := by
      apply add_le_add _ hsmall
      apply sum_le_sum
      intro p hp
      exact mean_cappedValuation_le (d.S₀_prime p hp) (supportModulus_pos w)
        (supportExponent_power_dvd (Nat.mem_primesLE.mpr ⟨hS p hp, d.S₀_prime p hp⟩))

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
def residueHeightMeanBound {a : ℕ} (d : MStarDataDiv a) (c : ℕ) : ℝ :=
  1 + Real.log d.growthConstant / Real.log (c : ℝ) +
    (Real.log d.K / Real.log (c : ℝ)) * (3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1))

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_residueHeight_le {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), (d.residueHeight c w b : ℝ)) ≤
        d.residueHeightMeanBound c := by
  let C := 1 + Real.log d.growthConstant / Real.log (c : ℝ)
  let k := Real.log d.K / Real.log (c : ℝ)
  have hk : 0 ≤ k := div_nonneg
    (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
  have hQ : (supportModulus w : ℝ) ≠ 0 := by exact_mod_cast (supportModulus_pos w).ne'
  calc
    _ ≤ (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), (C + k * (d.cappedRestExponent w b : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum (fun b hb => d.residueHeight_le_log_bound hc w b)) (by positivity)
    _ = C + k * ((1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), (d.cappedRestExponent w b : ℝ))) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      field_simp
      <;> ring
    _ ≤ C + k * ((∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) + 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.mean_cappedRestExponent_le hS) hk)
    _ = d.residueHeightMeanBound c := by unfold residueHeightMeanBound; dsimp [C, k]; ring

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_residueHeight_shift_le {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) (j : ℕ) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), (d.residueHeight c w (b + j) : ℝ)) ≤
        d.residueHeightMeanBound c := by
  rw [LambertDigits.Digits.Foundation.Resonant.sum_periodic_block (supportModulus w)
    (fun b => (d.residueHeight c w b : ℝ))
    (fun b => congrArg Nat.cast (d.residueHeight_eq_of_modEq hS
      (by simp [Nat.ModEq] : Nat.ModEq (supportModulus w) (b + supportModulus w) b) c)) j]
  exact d.mean_residueHeight_le hc hS

#check @ordinary_cappedRestExponent_le
#print axioms ordinary_cappedRestExponent_le
#check @mean_cappedRestExponent_le
#print axioms mean_cappedRestExponent_le
#check @residueHeightMeanBound
#print axioms residueHeightMeanBound
#check @mean_residueHeight_le
#print axioms mean_residueHeight_le
#check @mean_residueHeight_shift_le
#print axioms mean_residueHeight_shift_le

end MStarDataDiv
end LambertDigits.Normality.Divergence
