import LambertDigits.Foundations.Analytic.PaperCappedDecomposition

/-! Exact paper support/phase labels. -/
noncomputable section
open LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the common
recorded mark and original phase at one source. -/
def paperCappedLabel (r : ℕ) (X : ℝ) (m : ℕ) : ℤ × ℤ :=
  ((paperCappedPrimeRecord d X m).2,
   (((paperCappedPrimeRecord d X m).1 : ℤ) - (r : ℤ) * m) % t)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the exact
joint recorded label is periodic modulo Q once the fixed phase period divides Q. -/
theorem paperCappedLabelPeriodic (r : ℕ) (X : ℝ)
    (hperiod : t ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q X) :
    Function.Periodic (paperCappedLabel d r X) (LambertDigits.Arithmetic.Model.PaperParameter.Q X) := by
  intro m
  unfold paperCappedLabel
  rw [paperCappedPrimeRecordPeriodic d X m]
  apply Prod.ext
  · rfl
  · dsimp only
    obtain ⟨a, ha⟩ := hperiod
    have haZ : (LambertDigits.Arithmetic.Model.PaperParameter.Q X : ℤ) = (t : ℤ) * a := by
      exact_mod_cast ha
    push_cast
    simp [haZ, Int.sub_emod, Int.add_emod, Int.mul_emod]

/-- Paper: eq:res-capped-decomposition (Equation C.10), the printed
record preserves the joint actual mark/phase, including the zero mark,
on exactly the literal good event. -/
theorem paperCappedLabelEqOriginal (r : ℕ) {X u : ℝ} {m : ℕ}
    (hm : m ≠ 0) (hg : paperSourceGood X u m)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hPU : (P X : ℝ) ≤ meanBound X u) :
    paperCappedLabel d r X m =
      (d.unitMark m, ((d.exponent m : ℤ) - (r : ℤ) * m) % t) := by
  apply Prod.ext
  · exact (paperCappedSourceIdentities d hm hg hS hPU).1.symm
  · exact (paperCappedPhaseIdentity d hm hg hS hPU r).symm

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperCappedLabelPeriodic
#print axioms LambertDigits.Foundations.Analytic.paperCappedLabelEqOriginal
