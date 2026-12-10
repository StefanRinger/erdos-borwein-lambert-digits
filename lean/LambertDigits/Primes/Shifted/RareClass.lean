import LambertDigits.Primes.Shifted.CofactorCounting

/-! # The rare-divisor class in the three-class argument -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: the supported divisors with few prime factors.
-/
def rareDivisorSet (S : Set ℕ) (ε : ℝ) : Set ℕ :=
  {a | a ∈ S ∧ (ArithmeticFunction.cardFactors a : ℝ) ≤
    ε * Real.log (Real.log (a : ℝ))}

/-- `lem:ew`: the first class of actual multiples.
-/
def rareClass (S : Set ℕ) (X Y : ℕ) (ε : ℝ) : Finset ℕ :=
  divisorCofactorClass (rareDivisorSet S ε) X Y (fun _ _ => True)

/-- `lem:ew`: the assumed absolute reciprocal tail bounds the first class.
-/
theorem rareClass_log_bound {S : Set ℕ} {ε : ℝ} (hS : HasRareSmallOmega S ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℕ, 3 ≤ Y →
      ((rareClass S X Y ε).card : ℝ) ≤
        C * (X : ℝ) * (Real.log (Y : ℝ)) ^ (-ε) := by
  obtain ⟨C, hC, htail⟩ := hS
  refine ⟨C, hC, ?_⟩
  intro X Y hY
  have hid : (rareClass S X Y ε).card = multiplesCount (rareDivisorSet S ε) X Y := by
    simp [rareClass, divisorCofactorClass, multiplesCount]
  rw [hid]
  have ht : (∑ a ∈ (Ioc Y X).filter (fun a => a ∈ rareDivisorSet S ε), (1 : ℝ) / a) ≤
      C * (Real.log (Y : ℝ)) ^ (-ε) := by
    simpa only [rareDivisorSet, Set.mem_setOf_eq] using htail X Y hY
  have hh := (multiplesCount_le_reciprocal (rareDivisorSet S ε) X Y).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg X))
  convert hh using 1 <;> ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.rareClass_log_bound
