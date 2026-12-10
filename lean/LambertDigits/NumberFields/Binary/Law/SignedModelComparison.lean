import LambertDigits.NumberFields.Binary.Law.SignedKernelTransfer

/-! # Two genuine signed periodic records compared through the original mark -/
noncomputable section
open LambertDigits.Collision
open scoped Classical
namespace LambertDigits.NumberFields.Binary.Law

/-- Case II: two signed finite records have close
literal source pair means, each paid against its own arithmetic bad set.
No common bad label or unbounded correlation is substituted.
-/
theorem signedLabelMeansMismatchLe {c t : ℕ} (d : PartiallyActiveData c t)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (P₀ : ℕ)
    (hχ : ∀ p : ℕ, p.Prime → P₀ < p → χ (p : ZMod q) = (-1 : ℂ) ^ d.e p 1)
    (T : ℤ → ℂ) (hT : ∀ u, ‖T u‖ ≤ 1) (P k P' k' : ℕ)
    (hP₀ : P₀ ≤ P) (hP₀' : P₀ ≤ P')
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (hS' : ∀ p ∈ d.factors.S₀, p ≤ P')
    (b : ℕ) {u : ℝ} (hu : 0 < u) (hb : (b : ℝ) ≤ u) :
    ‖sourcesMean u (complexPairTest (d.signedPeriodicMark q P k χ T) b) -
      sourcesMean u (complexPairTest (d.signedPeriodicMark q P' k' χ T) b)‖ ≤
      12 * (LambertDigits.Binary.badTypeError P k + LambertDigits.Binary.badTypeError P' k') := by
  have hleft := sourceComplexPairMismatchLe
    (d.signedPeriodicMark q P k χ T) (d.signedMarkedTest T)
    (d.norm_signedPeriodicMark_le_one q P k χ T hT) (d.norm_signedMarkedTest_le_one T hT)
    P k b hu hb (M := 1) (by norm_num)
    (fun n hn hgood => d.signedPeriodicMark_eq_actual χ T hn hS
      (fun p hp hlarge => hχ p hp (hP₀.trans_lt hlarge)) hgood)
    (fun _ => (1 : ℂ)) (fun _ => by norm_num)
  have hright := sourceComplexPairMismatchLe
    (d.signedPeriodicMark q P' k' χ T) (d.signedMarkedTest T)
    (d.norm_signedPeriodicMark_le_one q P' k' χ T hT) (d.norm_signedMarkedTest_le_one T hT)
    P' k' b hu hb (M := 1) (by norm_num)
    (fun n hn hgood => d.signedPeriodicMark_eq_actual χ T hn hS'
      (fun p hp hlarge => hχ p hp (hP₀'.trans_lt hlarge)) hgood)
    (fun _ => (1 : ℂ)) (fun _ => by norm_num)
  simp only [mul_one] at hleft hright
  calc
    _ ≤ ‖sourcesMean u (complexPairTest (d.signedPeriodicMark q P k χ T) b) -
          sourcesMean u (complexPairTest (d.signedMarkedTest T) b)‖ +
        ‖sourcesMean u (complexPairTest (d.signedMarkedTest T) b) -
          sourcesMean u (complexPairTest (d.signedPeriodicMark q P' k' χ T) b)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 12 * LambertDigits.Binary.badTypeError P k + 12 * LambertDigits.Binary.badTypeError P' k' := by
      rw [norm_sub_rev (sourcesMean u (complexPairTest (d.signedMarkedTest T) b))]
      exact add_le_add hleft hright
    _ = _ := by ring

end LambertDigits.NumberFields.Binary.Law
