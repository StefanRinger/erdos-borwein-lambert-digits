import LambertDigits.Foundations.Analytic.SignedEventBounds

/-! # Exact small-prime saturation counts on signed arithmetic sources -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), the actual variable
saturation powers have reciprocal sum at most P times lambda to minus thirty. -/
theorem paperPrimePowerReciprocalSumLe (X : ℝ) (hlambda : 0 < lambda X) :
    (∑ p ∈ (P X).primesLE,
      ((p : ℝ) ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p)⁻¹) ≤
        (P X : ℝ) * (lambda X) ^ (-30 : ℝ) := by
  have hsub : (P X).primesLE ⊆ Icc 1 (P X) := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
  have hcard : ((P X).primesLE.card : ℝ) ≤ P X := by
    exact_mod_cast (show (P X).primesLE.card ≤ P X by simpa using card_le_card hsub)
  calc
    _ ≤ ∑ _p ∈ (P X).primesLE, (lambda X) ^ (-30 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact LambertDigits.Arithmetic.Model.PaperParameter.primePowerInverse_exponentQ_le X hlambda
        (Nat.mem_primesLE.mp hp).2
    _ = ((P X).primesLE.card : ℝ) * (lambda X) ^ (-30 : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Paper: eq:res-global-bad (Equation C.9), one signed source's
small-prime saturation cost is a true arithmetic prefix count, with the
printed powers p^k_p and without a residue-average assumption. -/
theorem signedPaperSaturationCountLe (X : ℝ) (hlambda : 0 < lambda X)
    (S : Finset ℕ) (b : ℤ) (V : ℕ)
    (hS : ∀ n ∈ S, 1 ≤ (n : ℤ) + b ∧ (n : ℤ) + b ≤ (V : ℤ)) :
    (∑ n ∈ S, if ∃ p ∈ (P X).primesLE,
      p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ signedSource n b
      then (1 : ℝ) else 0) ≤
        (V : ℝ) * (P X : ℝ) * (lambda X) ^ (-30 : ℝ) := by
  classical
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ (P X).primesLE,
        if p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ signedSource n b
        then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases h : ∃ p ∈ (P X).primesLE,
          p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ signedSource n b
      · rw [if_pos h]
        obtain ⟨p, hp, hdiv⟩ := h
        have hs := single_le_sum (s := (P X).primesLE)
          (f := fun q : ℕ => if q ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X q ∣ signedSource n b
            then (1 : ℝ) else 0) (fun q hq => by positivity) hp
        simpa only [if_pos hdiv] using hs
      · rw [if_neg h]
        positivity
    _ = ∑ p ∈ (P X).primesLE, ∑ n ∈ S,
        if p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ signedSource n b
        then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ p ∈ (P X).primesLE,
        (V : ℝ) / (p : ℝ) ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p := by
      apply sum_le_sum
      intro p hp
      simpa only [Nat.cast_pow] using signedDivisibilityCountLe S b V
        (pow_pos (Nat.mem_primesLE.mp hp).2.pos _) hS
    _ = (V : ℝ) * ∑ p ∈ (P X).primesLE,
        ((p : ℝ) ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p)⁻¹ := by
      rw [mul_sum]
      simp only [div_eq_mul_inv]
    _ ≤ (V : ℝ) * ((P X : ℝ) * (lambda X) ^ (-30 : ℝ)) :=
      mul_le_mul_of_nonneg_left (paperPrimePowerReciprocalSumLe X hlambda)
        (Nat.cast_nonneg V)
    _ = _ := by ring

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.paperPrimePowerReciprocalSumLe
#print axioms LambertDigits.Foundations.Analytic.signedPaperSaturationCountLe
