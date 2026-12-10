import LambertDigits.Foundations.Analytic.FreeDeletionMaskedNorms
import LambertDigits.Foundations.Analytic.LiteralCenteringExpression
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.BinCutoffGeometry

/-! The exact original complex C_j before applying a free deletion. -/
noncomputable section
open Finset LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the uncut numerical row retains
the original progression, fixed dilation phases and signed tuple weight.
-/
theorem paperFreeUncutRowLiteral {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h n : ℕ) (hn : 0 < n) :
    freeDeletionMaskedUncutRow P R eligible h (fun _ _ _ => True)
      (fun d q z => (z : ZMod ℓ) = b * ((q * d : ℕ) : ZMod ℓ))
      (fun d q => dilationPhase f g (q * d))
      (fun z => f z.toNat) (fun z => g z.toNat) (n : ℤ) =
    ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
      tuplePhasedCenteredProfile P q eligible f g ℓ b h n := by
  have hh := phased_uncut_row P hprime hdisjoint R eligible f g ℓ b h n hn
  simpa only [freeDeletionMaskedUncutRow, ite_mul, zero_mul, mul_ite, mul_zero,
    Int.cast_natCast] using hh

/-- Paper: as:deletion, exact identification of C_j
over its original real source T and with its original real denominator.
-/
theorem paperFreeUncutRealBinLiteral {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) (T : ℝ) :
    phasedRawBin P R eligible f g ℓ b h T =
      positivePrefix (fun n =>
        freeDeletionMaskedUncutRow P R eligible h (fun _ _ _ => True)
          (fun d q z => (z : ZMod ℓ) = b * ((q * d : ℕ) : ZMod ℓ))
          (fun d q => dilationPhase f g (q * d))
          (fun z => f z.toNat) (fun z => g z.toNat) (n : ℤ)) ⌊T⌋₊ / (T : ℂ) := by
  have hp : positivePrefix (fun n =>
      freeDeletionMaskedUncutRow P R eligible h (fun _ _ _ => True)
        (fun d q z => (z : ZMod ℓ) = b * ((q * d : ℕ) : ZMod ℓ))
        (fun d q => dilationPhase f g (q * d))
        (fun z => f z.toNat) (fun z => g z.toNat) (n : ℤ)) ⌊T⌋₊ =
      positivePrefix (fun n => ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        tuplePhasedCenteredProfile P q eligible f g ℓ b h n) ⌊T⌋₊ := by
    unfold positivePrefix
    apply sum_congr rfl
    intro n hn
    exact paperFreeUncutRowLiteral P hprime hdisjoint R eligible f g ℓ b h (n + 1) (by omega)
  rw [hp]
  simp only [phasedRawBin, positivePrefix_sum_finite, positivePrefix_const_mul, sum_div,
    mul_div_assoc]

/-- Paper: as:deletion, normalization at the real scale
is exactly a coefficient of norm at most one times the floor prefix.
-/
theorem paperFreeRealNormalization (F : ℕ → ℂ) (T : ℝ) (hT : 0 < T) :
    positivePrefix F ⌊T⌋₊ / (T : ℂ) =
      (((⌊T⌋₊ : ℕ) : ℂ) / (T : ℂ)) * (positivePrefix F ⌊T⌋₊ / (⌊T⌋₊ : ℂ)) ∧
    ‖((⌊T⌋₊ : ℕ) : ℂ) / (T : ℂ)‖ ≤ 1 := by
  exact ⟨(prefix_scalar_real_denominator F ⌊T⌋₊ T).symm,
    floor_cutoff_weight_norm_le T hT⟩

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperFreeUncutRowLiteral
#print axioms LambertDigits.Foundations.Analytic.paperFreeUncutRealBinLiteral
#print axioms LambertDigits.Foundations.Analytic.paperFreeRealNormalization
