import LambertDigits.Primes.Shifted.CofactorCounting
import LambertDigits.Primes.Shifted.OmegaDeviations
import LambertDigits.Primes.Shifted.WeightedReciprocalTail

/-! # The second class with a divisor below the square root -/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: small cofactors in the range where the divisor is at most sqrt(X).
-/
def smallCofactorClass (S : Set ℕ) (X Y : ℕ) (z : ℝ) : Finset ℕ :=
  divisorCofactorClass {a | a ∈ S ∧ a ≤ Nat.sqrt X} X Y
    (fun a m => (smallOmega a m : ℝ) ≤ z * Real.log (Real.log (a : ℝ)))

/-- `lem:ew`: the small-divisor portion of the second class has a uniform logarithmic rate.
-/
theorem smallCofactorClass_log_bound {S : Set ℕ} (hS : HasLogCountingBound S)
    {z : ℝ} (hz0 : 1 / 2 ≤ z) (hz1 : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 3 ≤ Y →
      ((smallCofactorClass S X Y z).card : ℝ) ≤
        C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-omegaRate z) := by
  have hz : 0 < z := by linarith
  have hδ : 0 < omegaRate z := by
    have hh := omegaRate_quadratic hz0 (by linarith : z ≤ 3 / 2)
    have hp : 0 < (z - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    linarith
  obtain ⟨C₁, hC₁, hdev⟩ := exists_lower_log_deviation hz hz1
  obtain ⟨C₂, hC₂, htail⟩ := weighted_reciprocal_tail_of_log_counting hS hδ
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro X Y hY
  let A := (Ioc Y X).filter (fun a => a ∈ S ∧ a ≤ Nat.sqrt X)
  have hcount : ((smallCofactorClass S X Y z).card : ℝ) ≤
      ∑ a ∈ A, (lowerOmegaCount a (X / a) (z * Real.log (Real.log a)) : ℝ) := by
    dsimp only [smallCofactorClass, lowerOmegaCount, A]
    have hn := divisorCofactorClass_card_le {a | a ∈ S ∧ a ≤ Nat.sqrt X} X Y
      (fun a m => (smallOmega a m : ℝ) ≤ z * Real.log (Real.log (a : ℝ)))
    simp only [Set.mem_setOf_eq] at hn
    exact_mod_cast hn
  have hterm (a : ℕ) (ha : a ∈ A) :
      (lowerOmegaCount a (X / a) (z * Real.log (Real.log a)) : ℝ) ≤
        C₁ * (X : ℝ) * ((1 : ℝ) / a * (Real.log (a : ℝ)) ^ (-omegaRate z)) := by
    obtain ⟨haI, haS, hasqrt⟩ := mem_filter.mp ha
    have haY : Y < a := (mem_Ioc.mp haI).1
    have ha0 : 0 < a := by omega
    have haa : a * a ≤ X := by simpa only [pow_two] using (Nat.le_sqrt.mp hasqrt)
    have hax : a ≤ X / a := (Nat.le_div_iff_mul_le ha0).mpr haa
    have hh := hdev a (X / a) (by omega) hax
    have hfloor : ((X / a : ℕ) : ℝ) ≤ (X : ℝ) / a := Nat.cast_div_le
    have hpow : 0 ≤ (Real.log (a : ℝ)) ^ (-omegaRate z) :=
      Real.rpow_nonneg (Real.log_natCast_nonneg a) _
    calc
      _ ≤ C₁ * ((X / a : ℕ) : ℝ) * (Real.log (a : ℝ)) ^ (-omegaRate z) := hh
      _ ≤ C₁ * ((X : ℝ) / a) * (Real.log (a : ℝ)) ^ (-omegaRate z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hC₁.le) hpow
      _ = _ := by ring
  have hsum : (∑ a ∈ A, (1 : ℝ) / a * (Real.log (a : ℝ)) ^ (-omegaRate z)) ≤
      C₂ * (Real.log (Y : ℝ)) ^ (-omegaRate z) := by
    refine (sum_le_sum_of_subset_of_nonneg (s := A)
      (t := (Ioc Y X).filter (fun a => a ∈ S)) ?_ ?_).trans (htail X Y hY)
    · intro a ha
      obtain ⟨haI, haS, hasqrt⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨haI, haS⟩
    · intro a ha ha'
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_natCast_nonneg a) _)
  have hh := hcount.trans (sum_le_sum hterm)
  rw [← mul_sum] at hh
  have hfinal := hh.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  convert hfinal using 1 <;> ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.smallCofactorClass_log_bound
