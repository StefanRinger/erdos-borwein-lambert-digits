import LambertDigits.NumberFields.Binary.TwistedIdeals.EulerLog

/-! # The Euler error constant is independent of the character and modulus -/
noncomputable section
open LambertDigits.Applications.Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

theorem twistedRealSeries_log_split_error_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic →
      ∀ s : ℝ, 1 < s →
      |Real.log (twistedRealSeries K χ s) - (Module.finrank ℚ K : ℝ) *
        (∑' p : Nat.Primes, twistedSplitPrimeTerm K χ s p)| ≤ C := by
  refine ⟨∑' p : Nat.Primes, idealPrimeLogMajorant K p,
    tsum_nonneg (idealPrimeLogMajorant_nonneg K), ?_⟩
  intro q χ hχ s hs
  have hh := tsum_of_norm_bounded
    (f := fun p : Nat.Primes => twistedLocalLog K χ s p -
      (Module.finrank ℚ K : ℝ) * twistedSplitPrimeTerm K χ s p)
    (idealPrimeLogMajorant_summable K).hasSum
    (fun p => (by simpa only [Real.norm_eq_abs] using twistedLocalLog_error_majorant K χ hχ p hs.le))
  rw [(twistedLocalLog_summable K χ hχ hs).tsum_sub
    ((twistedSplitPrimeTerm_summable K χ hχ hs).mul_left (Module.finrank ℚ K : ℝ)),
    tsum_mul_left, Real.norm_eq_abs, ← twistedRealSeries_log_eq K χ hχ hs] at hh
  exact hh

end LambertDigits.NumberFields.Binary.TwistedIdeals
