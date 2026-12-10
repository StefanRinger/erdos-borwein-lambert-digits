import LambertDigits.Rates.EffectiveModel
import LambertDigits.Sieve.IntegerShifts

/-! # The signed arithmetic model at explicit numerical thresholds

The unchanged natural-shift estimate is transported to actual integer
shifts. The source residue class and the error bound are preserved.
-/

noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve
open LambertDigits.Rates.EffectiveSieve
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- `thm:rate-pisot`: the integer-shift model at displayed
finite numerical thresholds, with no asymptotic threshold witness.
-/
theorem integer_model_explicit (N ξ : ℝ)
    (hN : exp (max 6 modelLogThreshold) ≤ N)
    (hξ : max 65 (explicitSieveThreshold+1) ≤ ξ)
    (hupper : ξ ≤ 2*log (log N))
    (Q : ℕ) (hQ : 0 < Q) (hQN : (Q : ℝ) ≤ N^(1/8 : ℝ))
    (T : Finset ℤ) (P : Finset ℕ) (hT : (T.card : ℝ) ≤ ξ^3)
    (hwindow : modelPrimeWeightThreshold ≤ N^((ξ^4)⁻¹))
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ)-u| < ξ^12)
    (hP : ∀ p ∈ P, p.Prime ∧ ξ^12 < (p : ℝ) ∧
      (p : ℝ) ≤ N^((ξ^4)⁻¹) ∧ p.Coprime Q) (s : Fin Q) :
    Nonempty (IntegerModelCoupling N ξ Q T P s) := by
  have hN6 : exp (6 : ℝ) ≤ N := (exp_le_exp.mpr (le_max_left _ _)).trans hN
  have hN4 : 4 ≤ N := by linarith [add_one_le_exp (6 : ℝ)]
  have hS : (probe N Q s).Nonempty :=
    initial_class_nonempty hQ (two_mul_modulus_le_of_eighth hN4 hQN)
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have htv := count_tv_le_explicit N ξ hN hξ hupper Q hQ hQN
    (natShifts T P) P
    (by simpa only [nat_shifts_card T P hPprime] using hT)
    hwindow (nat_shifts_diameter T P hPprime hdiam) hP s
  obtain ⟨C⟩ := (count_coupling_iff_tv N ξ Q (natShifts T P) P s hS).mpr htv
  exact integer_coupling_of_nat_coupling N ξ Q T P s hS hPprime C

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.integer_model_explicit
