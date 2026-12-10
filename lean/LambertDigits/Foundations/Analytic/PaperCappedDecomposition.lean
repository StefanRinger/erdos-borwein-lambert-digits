import LambertDigits.Foundations.Analytic.PaperSmallPrimeParameters
import LambertDigits.Foundations.Analytic.SmallPrimeFactorExpansion

/-! # The two original single-source identities in Appendix
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.NumberFields.Galois
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-capped-decomposition (Equation C.10), the joint
periodic record agrees with the actual gcd record on the literal good event. -/
theorem paperCappedPrimeRecordEqGcd {X u : ℝ} {m : ℕ}
    (hm : m ≠ 0) (hg : paperSourceGood X u m)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X) :
    paperCappedPrimeRecord d X m =
      (d.exponent (Nat.gcd (LambertDigits.Arithmetic.Model.PaperParameter.Q X) m),
       d.unitMark (Nat.gcd (LambertDigits.Arithmetic.Model.PaperParameter.Q X) m)) := by
  have hunsat : ∀ p ∈ (P X).primesLE,
      ¬ p ^ LambertDigits.Arithmetic.Model.PaperParameter.exponentQ X p ∣ m := by
    intro p hp
    exact hg.2.1 p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)
  have heq := cappedSmallRecordEqOfGood d (w X) hm hunsat
    (paperSourceGoodValuationBounds hg d.factors.P₀).1
  have hS' : d.factors.S₀ ⊆ (LambertDigits.Arithmetic.Model.PaperParameter.P X).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hS p hp, d.factors.S₀_prime p hp⟩
  exact heq.trans (rawSmallRecordEqPaperGcd d hS' hm hunsat)

/-- Paper: eq:res-capped-decomposition (Equation C.10), both original
pointwise identities use the printed Q, actual middle window, and capped
upper active Omega count, including zero-valued original marks. -/
theorem paperCappedSourceIdentities {X u : ℝ} {m : ℕ}
    (hm : m ≠ 0) (hg : paperSourceGood X u m)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hPU : (P X : ℝ) ≤ meanBound X u) :
    d.unitMark m = (paperCappedPrimeRecord d X m).2 ∧
      d.exponent m = t *
        (windowCount (middleActiveWindow d.factors.P₀ X u) m +
          paperUpperActiveCount d.factors.P₀ X u m) +
            (paperCappedPrimeRecord d X m).1 := by
  have hh := d.gcd_quotient_exponent_unit
    (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos X).ne' hm (one_dvd _)
    (fun p hp hdiv => paperModulusPrimeDivisorBound X hp hdiv)
    (paperPrimeCapsDominate hm hg) hg.1 hS
  simp only [Nat.div_one] at hh
  have hcount := active_large_prime_factors_window (P := LambertDigits.Arithmetic.Model.PaperParameter.P X) d.factors.P₀ hm hPU
  have hupper := upperActiveOmegaEqCard d.factors.P₀ hm hPU hg.1
  rw [← hupper, ← paperUpperActiveCountEq d.factors.P₀ hg] at hcount
  have hrecord := paperCappedPrimeRecordEqGcd d hm hg hS
  rw [hrecord]
  constructor
  · exact hh.2
  · rw [hh.1, hcount]
    change d.exponent _ + t * (_ + _) = t * (_ + _) + d.exponent _
    exact Nat.add_comm _ _

/-- Paper: eq:res-capped-decomposition (Equation C.10), the phase
of the original exponent equals the phase of the printed record on the
good event, with the original source integer and arbitrary reading r. -/
theorem paperCappedPhaseIdentity {X u : ℝ} {m : ℕ}
    (hm : m ≠ 0) (hg : paperSourceGood X u m)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P X)
    (hPU : (P X : ℝ) ≤ meanBound X u) (r : ℕ) :
    ((d.exponent m : ℤ) - (r : ℤ) * m) % t =
      (((paperCappedPrimeRecord d X m).1 : ℤ) - (r : ℤ) * m) % t := by
  rw [(paperCappedSourceIdentities d hm hg hS hPU).2]
  push_cast
  simp [Int.add_emod, Int.sub_emod, Int.mul_emod]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperCappedPrimeRecordEqGcd
#print axioms LambertDigits.Foundations.Analytic.paperCappedSourceIdentities
#print axioms LambertDigits.Foundations.Analytic.paperCappedPhaseIdentity
