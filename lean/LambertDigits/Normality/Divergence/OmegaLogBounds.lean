import LambertDigits.Normality.Divergence.OmegaPrefix
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeReciprocalTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem primeReciprocalExpBound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6) ≤
        C * Real.log (2 * (N : ℝ)) := by
  obtain ⟨Cm, hCm⟩ := LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.primeReciprocalInput
  refine ⟨Real.exp (Cm + 6), Real.exp_pos _, ?_⟩
  intro N hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hcut : LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.sievePrimesUpTo (N : ℝ) = N.primesLE := by
    ext p
    simp only [LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations.sievePrimesUpTo, mem_filter,
      mem_Iic, Nat.floor_natCast, Nat.mem_primesLE]
  have hM := (abs_le.mp (hCm (N : ℝ) hN2)).2
  rw [hcut] at hM
  calc
    _ ≤ Real.exp ((Cm + 6) + Real.log (Real.log (N : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (Cm + 6) * Real.log (N : ℝ) := by
      rw [Real.exp_add, Real.exp_log hlogN]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.log_le_log hN0 (by linarith)) (Real.exp_pos _).le

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem omegaTwoFactor_le_log (N : ℕ) (hN : 1 ≤ N) :
    omegaTwoFactor N ≤
      (2 / Real.log 2) * Real.log (2 * (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmono : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log hN0 (by linarith)
  have hbase : Real.log (2 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb N 2
  have hlog' : (Nat.log 2 N : ℝ) ≤ Real.log (2 * (N : ℝ)) / Real.log 2 :=
    hlog.trans (div_le_div_of_nonneg_right hmono hlog2.le)
  have hone : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa only [one_mul] using hbase)
  unfold omegaTwoFactor
  calc
    _ ≤ 2 * (Real.log (2 * (N : ℝ)) / Real.log 2) := by linarith
    _ = _ := by ring

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.primeReciprocalExpBound
#print axioms LambertDigits.Normality.Divergence.primeReciprocalExpBound
#check LambertDigits.Normality.Divergence.omegaTwoFactor_le_log
#print axioms LambertDigits.Normality.Divergence.omegaTwoFactor_le_log
