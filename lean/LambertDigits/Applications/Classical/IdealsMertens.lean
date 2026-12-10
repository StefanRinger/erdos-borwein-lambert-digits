import LambertDigits.Applications.Classical.IdealsEulerFactors
import LambertDigits.Applications.Classical.IdealsEulerLog
import LambertDigits.Applications.Classical.AbelMertens
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The Mertens law for the actual completely split primes

The paper's derivation is assembled from the actual local Euler factors,
the existing Dedekind zeta pole, and the universal comparison of Abel sums
and prefixes. No new Mertens or Chebotarev assumption is introduced.
-/

noncomputable section
open Filter
open scoped Topology NumberField BigOperators Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K]

theorem idealRealZeta_log_eq_tsum_localLog {s : ℝ} (hs : 1 < s) :
    Real.log (idealRealZeta K s) = ∑' p : Nat.Primes, idealLocalLog K s p := by
  have hsum : HasSum (fun p : Nat.Primes => Real.log (idealEulerFactor K s p))
      (∑' p : Nat.Primes, idealLocalLog K s p) := by
    apply (idealLocalLog_summable K hs).hasSum.congr_fun
    intro p
    exact idealEulerFactor_log_eq_sum K hs p.2
  have hp := Real.hasProd_of_hasSum_log
    (fun p : Nat.Primes => idealEulerFactor_pos K hs p.2) hsum
  have heq := hp.unique (idealRealZeta_eulerProduct K hs)
  rw [← heq, Real.log_exp]

theorem idealRealZeta_log_split_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s →
      |Real.log (idealRealZeta K s) - (Module.finrank ℚ K : ℝ) *
        selectedPrimeDirichletSum (idealCompletelySplitPrimes K) s| ≤ C := by
  refine ⟨∑' p : Nat.Primes, idealPrimeLogMajorant K p,
    tsum_nonneg (idealPrimeLogMajorant_nonneg K), ?_⟩
  intro s hs
  rw [idealRealZeta_log_eq_tsum_localLog K hs]
  exact idealLocalLog_tsum_error K hs

/-- The precise bounded Abel law required by the universal prime comparison. -/
theorem idealCompletelySplitPrimes_primeAbelBound :
    PrimeAbelBound (idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨D, hD, hEuler⟩ := idealRealZeta_log_split_error K
  obtain ⟨C, hC, hPole⟩ := dedekindZeta_logNorm_pole_error_bounded K
  have hd : (0 : ℝ) < Module.finrank ℚ K :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  refine ⟨(C + D) / (Module.finrank ℚ K : ℝ), by positivity, ?_⟩
  filter_upwards [hPole, self_mem_nhdsWithin] with s hp hs
  rw [idealRealZeta_norm K hs] at hp
  have he := hEuler s hs
  have hsum :
      |(Module.finrank ℚ K : ℝ) * selectedPrimeDirichletSum (idealCompletelySplitPrimes K) s -
        Real.log (1 / (s - 1))| ≤ C + D := by
    rw [abs_le] at he hp ⊢
    constructor <;> linarith
  have heq :
      selectedPrimeDirichletSum (idealCompletelySplitPrimes K) s -
          (1 / (Module.finrank ℚ K : ℝ)) * Real.log (1 / (s - 1)) =
        ((Module.finrank ℚ K : ℝ) * selectedPrimeDirichletSum (idealCompletelySplitPrimes K) s -
          Real.log (1 / (s - 1))) / (Module.finrank ℚ K : ℝ) := by
    field_simp [hd.ne']
  rw [heq, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right hsum hd.le

/-- The actual Mertens law, derived from the paper's pole/Euler/Chebyshev argument. -/
theorem idealCompletelySplitPrimes_activeMertens :
    LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ)) :=
  activeMertens_of_primeAbelBound _ _ (idealCompletelySplitPrimes_primeAbelBound K)

#print axioms idealRealZeta_log_eq_tsum_localLog
#print axioms idealRealZeta_log_split_error
#print axioms idealCompletelySplitPrimes_primeAbelBound
#print axioms idealCompletelySplitPrimes_activeMertens

end LambertDigits.Applications.Classical
