import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedRawBin
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedFullTerm

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical BigOperators

/-- Paper: as:centering, the literal complex C_j expression:
source first, then numerical tuple/padding pairs, unchanged real denominator.
-/
def literalNumericalCenteringBin {J:ℕ} (P:Fin J→Finset ℕ) (R:Finset ℕ)
    (eligible:ℕ→ℕ→Prop) (f g:ℕ→ℂ) (ℓ:ℕ) [NeZero ℓ]
    (b:ZMod ℓ) (h:ℕ) (T:ℝ) : ℂ :=
  positivePrefix (fun n => ∑d∈primeTupleDivisors P,∑q∈R,
    if eligible d q then
      dilationPhase f g (q*d)*(actualPaddingCoefficient q:ℂ)*
        natDivisibilityIndicator q n *
        (if (n:ZMod ℓ)=b*((q*d:ℕ):ZMod ℓ) then (1:ℂ) else 0)*
        (centeredTuple d.primeFactors (n:ℤ):ℂ)*f n*g (n+h*(q*d))
    else 0) ⌊T⌋₊/(T:ℂ)

/-- Paper: as:centering, the actual existing phased raw
bin is exactly the printed C_j, with ζ(qd), both arithmetic indicators,
the signed centered product, and the original normalization.
-/
theorem phasedRawBinEqLiteralCenteredSum {J:ℕ} (P:Fin J→Finset ℕ)
    (hp:∀j,∀p∈P j,p.Prime)
    (hd:∀j k,k≠j → Disjoint (P j) (P k))
    (R:Finset ℕ) (eligible:ℕ→ℕ→Prop) (f g:ℕ→ℂ)
    (ℓ:ℕ) [NeZero ℓ] (b:ZMod ℓ) (h:ℕ) (T:ℝ) :
    phasedRawBin P R eligible f g ℓ b h T =
      literalNumericalCenteringBin P R eligible f g ℓ b h T := by
  have hprof (n:ℕ) :
      (∑q∈R,(actualPaddingCoefficient q:ℂ)*tuplePhasedCenteredProfile P q eligible f g ℓ b h n) =
      ∑d∈primeTupleDivisors P,∑q∈R,
        if eligible d q then
          dilationPhase f g (q*d)*(actualPaddingCoefficient q:ℂ)*
            natDivisibilityIndicator q n *
            (if (n:ZMod ℓ)=b*((q*d:ℕ):ZMod ℓ) then (1:ℂ) else 0)*
            (centeredTuple d.primeFactors (n:ℤ):ℂ)*f n*g (n+h*(q*d))
        else 0 := by
    rw [primeTupleDivisors,sum_image]
    · rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      unfold tuplePhasedCenteredProfile
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      by_cases he : eligible (∏j,(x j).val) q <;>
        by_cases hb : (n:ZMod ℓ)=b*((q*∏j,(x j).val:ℕ):ZMod ℓ) <;>
        simp [he,hb,phasedProgressionPair,progressionSequence] <;> ring
    · intro x hx y hy he
      exact primeTuple_injective hp hd he
  have hfun := funext hprof
  have heq := congrArg (fun F:ℕ→ℂ => positivePrefix F ⌊T⌋₊/(T:ℂ)) hfun
  simpa only [literalNumericalCenteringBin,phasedRawBin,positivePrefix_sum_finite,
    positivePrefix_const_mul,sum_div,mul_div_assoc] using heq

/-- Paper: as:centering, the original base-pair notation is
exactly the printed complex progression-restricted prefix.
-/
theorem phasedBasePairEqLiteralPrefix (f g:ℕ→ℂ) (ℓ:ℕ) [NeZero ℓ]
    (b:ZMod ℓ) (h:ℕ) (x:ℝ) :
    positivePrefix (phasedBasePair f g ℓ b h) ⌊x⌋₊/(x:ℂ) =
      positivePrefix (fun n => if (n:ZMod ℓ)=b then f n*g (n+h) else 0) ⌊x⌋₊/(x:ℂ) := by
  congr 2
  funext n
  simp [phasedBasePair,progressionSequence,ite_mul]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.phasedRawBinEqLiteralCenteredSum
#print axioms LambertDigits.Foundations.Analytic.phasedBasePairEqLiteralPrefix
