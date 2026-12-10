import LambertDigits.Foundations.Analytic.SmallPrimeRecordBounds
import LambertDigits.Foundations.Analytic.PaperOutsideValuations
import LambertDigits.NumberFields.Galois.LowFrequencyModel

/-! # The literal record at the outer real paper parameter -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-capped-decomposition (Equation C.10), the common
small-prime exponent and mark at the exact printed outer parameter. -/
def paperCappedPrimeRecord {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)
    (X : ℝ) (m : ℕ) : ℕ × ℤ :=
  cappedSmallRecord d (P X) (LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X) (w X) m

/-- Paper: eq:res-capped-decomposition (Equation C.10), the upper
active remainder retains multiplicities before the printed cap. -/
def paperUpperActiveCount (P₀ : Set ℕ) (X u : ℝ) (m : ℕ) : ℕ :=
  min (OmegaIn {p | p ∈ P₀ ∧ meanBound X u < (p : ℝ)} m) (w X)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the modulus
of the joint capped record is exactly the printed Q, without enlargement. -/
theorem paperRecordModulusEq (X : ℝ) :
    smallPrimeRecordModulus (P X) (LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X) =
      LambertDigits.Arithmetic.Model.PaperParameter.Q X := rfl

/-- Paper: eq:res-capped-decomposition (Equation C.10), the two
record components are periodic together at the actual modulus. -/
theorem paperCappedPrimeRecordPeriodic {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (X : ℝ) :
    Function.Periodic (paperCappedPrimeRecord d X) (LambertDigits.Arithmetic.Model.PaperParameter.Q X) := by
  intro m
  apply cappedSmallRecordModEq
  rw [paperRecordModulusEq]
  change (m + LambertDigits.Arithmetic.Model.PaperParameter.Q X) % LambertDigits.Arithmetic.Model.PaperParameter.Q X =
    m % LambertDigits.Arithmetic.Model.PaperParameter.Q X
  simp

/-- Paper: eq:res-capped-decomposition (Equation C.10), the actual
recorded exponent satisfies the exact bound at every source integer. -/
theorem paperCappedPrimeRecordBounds {c t : ℕ}
    (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t) (X : ℝ) (m : ℕ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) :
    0 ≤ ((paperCappedPrimeRecord d X m).1 : ℝ) ∧
      ((paperCappedPrimeRecord d X m).1 : ℝ) ≤ d.initialExponent + d.C * w X :=
  cappedSmallExponentBounds d _ _ _ hS

/-- Paper: eq:res-capped-decomposition (Equation C.10), the printed
saturation exclusion provides exactly the factorization cap used by
the existing gcd arithmetic, including primes dividing the modulus. -/
theorem paperPrimeCapsDominate {X u : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hg : paperSourceGood X u m) :
    ∀ p : ℕ, p.Prime → p ≤ P X →
      m.factorization p ≤ (LambertDigits.Arithmetic.Model.PaperParameter.Q X).factorization p := by
  intro p hp hpP
  have heQ : LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ≤
      (LambertDigits.Arithmetic.Model.PaperParameter.Q X).factorization p :=
    (hp.pow_dvd_iff_le_factorization (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos X).ne').mp
      (LambertDigits.Arithmetic.Model.PaperParameter.primePower_dvd_Q (Nat.mem_primesLE.mpr ⟨hpP, hp⟩))
  have hlt : m.factorization p < LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p := by
    by_contra! hge
    exact hg.2.1 p hp hpP ((hp.pow_dvd_iff_le_factorization hm).mpr hge)
  exact hlt.le.trans heQ

/-- Paper: eq:res-capped-decomposition (Equation C.10), the upper
cap is inactive on the actual good event. -/
theorem paperUpperActiveCountEq {X u : ℝ} {m : ℕ} (P₀ : Set ℕ)
    (hg : paperSourceGood X u m) :
    paperUpperActiveCount P₀ X u m =
      OmegaIn {p | p ∈ P₀ ∧ meanBound X u < (p : ℝ)} m := by
  exact min_eq_left (paperSourceGoodValuationBounds hg P₀).2

/-- Paper: eq:res-capped-decomposition (Equation C.10), both caps
are globally bounded, independently of whether the source is good. -/
theorem paperUpperActiveCountLe (P₀ : Set ℕ) (X u : ℝ) (m : ℕ) :
    paperUpperActiveCount P₀ X u m ≤ w X := min_le_right _ _

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperRecordModulusEq
#print axioms LambertDigits.Foundations.Analytic.paperCappedPrimeRecordPeriodic
#print axioms LambertDigits.Foundations.Analytic.paperCappedPrimeRecordBounds
#print axioms LambertDigits.Foundations.Analytic.paperPrimeCapsDominate
#print axioms LambertDigits.Foundations.Analytic.paperUpperActiveCountEq
#print axioms LambertDigits.Foundations.Analytic.paperUpperActiveCountLe
