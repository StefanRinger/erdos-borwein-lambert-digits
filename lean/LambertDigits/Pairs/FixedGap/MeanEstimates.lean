import LambertDigits.Pairs.FixedGap.ModelParameters
import LambertDigits.Arithmetic.Model.Mertens

/-! # The actual Skellam mean: μ = λ + O(log λ) -/

noncomputable section
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the literal mean
has lower endpoint ceil(λ¹²), as in the paper. -/
theorem modelMeanEqPrimeWindow (u : ℝ) :
    modelMean u = LambertDigits.Arithmetic.Model.primeWindow (primeCutoff u : ℝ) (modelUpperEndpoint u) := by
  have he : modelPrimes u = (⌊modelUpperEndpoint u⌋₊).primesLE.filter
      (fun p : ℕ => (primeCutoff u : ℝ) < p) := by
    ext p
    simp only [modelPrimes, mem_filter, mem_range, Nat.mem_primesLE, Nat.cast_lt]
    constructor
    · rintro ⟨hp, hprime, hlow⟩
      exact ⟨⟨by omega, hprime⟩, hlow⟩
    · rintro ⟨⟨hp, hprime⟩, hlow⟩
      exact ⟨by omega, hprime, hlow⟩
  simp only [modelMean, LambertDigits.Arithmetic.Model.primeWindow, he, one_div]

/-- Paper: app:proof-single-gap (Appendix C.2), exact upper
endpoint logarithm for the literal model prime window. -/
theorem logLogModelUpper {u : ℝ} (hu : 1 < u) (hlam : 0 < LambertDigits.Correlation.Interface.lam u) :
    log (log (modelUpperEndpoint u)) =
      LambertDigits.Correlation.Interface.lam u - 4 * log (LambertDigits.Correlation.Interface.lam u) := by
  rw [modelUpperEndpoint, rpow_def_of_pos (by linarith), log_exp,
    log_mul (log_pos hu).ne' (inv_ne_zero (pow_ne_zero 4 hlam.ne')),
    log_inv, log_pow]
  simp only [Nat.cast_ofNat, LambertDigits.Correlation.Interface.lam]
  ring

/-- Paper: app:proof-single-gap (Appendix C.2), rounding P upward
changes its polynomial size by at most a factor two. -/
theorem primeCutoffBounds {u : ℝ} (hlam : 1 ≤ LambertDigits.Correlation.Interface.lam u) :
    LambertDigits.Correlation.Interface.lam u ^ 12 ≤ (primeCutoff u : ℝ) ∧
      (primeCutoff u : ℝ) ≤ 2 * LambertDigits.Correlation.Interface.lam u ^ 12 := by
  exact ⟨Nat.le_ceil _, LambertDigits.Arithmetic.Model.PaperParameter.P_le_two_lambda_pow hlam⟩

/-- Paper: app:proof-single-gap (Appendix C.2), the lower endpoint
contributes at most 13 log λ to the Mertens difference. -/
theorem logLogPrimeCutoffBounds {u : ℝ}
    (hlam : 1 ≤ LambertDigits.Correlation.Interface.lam u) (hnu : 1 ≤ log (LambertDigits.Correlation.Interface.lam u)) :
    0 ≤ log (log (primeCutoff u : ℝ)) ∧
      log (log (primeCutoff u : ℝ)) ≤ 13 * log (LambertDigits.Correlation.Interface.lam u) ∧
      log (primeCutoff u : ℝ) ≤ 13 * log (LambertDigits.Correlation.Interface.lam u) := by
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hP := primeCutoffBounds hlam
  have hlo : 12 * log (LambertDigits.Correlation.Interface.lam u) ≤ log (primeCutoff u : ℝ) := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (pow_pos hlam0 12) hP.1
  have hhi : log (primeCutoff u : ℝ) ≤ 13 * log (LambertDigits.Correlation.Interface.lam u) :=
    LambertDigits.Arithmetic.Model.PaperParameter.log_P_le_thirteen_nu hlam hnu
  refine ⟨log_nonneg (by linarith), ?_, hhi⟩
  exact (log_le_self (by linarith)).trans hhi

/-- Paper: app:proof-single-gap (Appendix C.2), the actual prime
window is nonempty in its endpoint order for every sufficiently large u. -/
theorem modelUpperAboveCutoffEventually :
    ∀ᶠ u : ℝ in atTop, (primeCutoff u : ℝ) ≤ modelUpperEndpoint u := by
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((tendsto_exp_div_pow_atTop 5).comp lambdaTendstoAtTop).eventually_ge_atTop 13]
      with u hlam hnu hu hexp
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hpow : 13 * LambertDigits.Correlation.Interface.lam u ^ 5 ≤ log u := by
    have h := (le_div_iff₀ (pow_pos hlam0 5)).mp hexp
    rwa [show exp (LambertDigits.Correlation.Interface.lam u) = log u from exp_log (log_pos hu)] at h
  have hlogP := (logLogPrimeCutoffBounds hlam hnu).2.2
  have hnuLam : log (LambertDigits.Correlation.Interface.lam u) ≤ LambertDigits.Correlation.Interface.lam u := log_le_self hlam0.le
  have hfrac : 13 * LambertDigits.Correlation.Interface.lam u ≤ log u * (LambertDigits.Correlation.Interface.lam u ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hlam0 4)).mpr
    nlinarith
  have hPpos : (0 : ℝ) < primeCutoff u :=
    (pow_pos hlam0 12).trans_le (primeCutoffBounds hlam).1
  have hUpos : 0 < modelUpperEndpoint u := rpow_pos_of_pos (by linarith) _
  apply (log_le_log_iff hPpos hUpos).mp
  rw [modelUpperEndpoint, rpow_def_of_pos (by linarith), log_exp]
  linarith

/-- Paper: app:proof-single-gap (Appendix C.2), Mertens applied to
the exact prime window, not a surrogate Poisson parameter. -/
theorem modelMeanMainEstimate :
    ∀ᶠ u : ℝ in atTop,
      |modelMean u - (LambertDigits.Correlation.Interface.lam u - 4 * log (LambertDigits.Correlation.Interface.lam u) -
        log (log (primeCutoff u : ℝ)))| ≤ 1 := by
  obtain ⟨X₀, _hX₀, hX⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 (by norm_num)
  have hbottom : Tendsto (fun u => LambertDigits.Correlation.Interface.lam u ^ 12) atTop atTop :=
    (tendsto_pow_atTop (by decide : (12 : ℕ) ≠ 0)).comp lambdaTendstoAtTop
  filter_upwards [hbottom.eventually_ge_atTop X₀, modelUpperAboveCutoffEventually,
    lambdaTendstoAtTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)]
      with u hbottom horder hlam hu
  have hp := hbottom.trans (primeCutoffBounds hlam).1
  have hh := hX (primeCutoff u : ℝ) (modelUpperEndpoint u) hp horder
  rwa [← modelMeanEqPrimeWindow, logLogModelUpper hu (by linarith)] at hh

/-- Paper: app:proof-single-gap (Appendix C.2), the actual mean
deviation and a positive lower bound sufficient for relative local laws. -/
theorem modelMeanDeviationEventually :
    ∀ᶠ u : ℝ in atTop,
      0 ≤ LambertDigits.Correlation.Interface.lam u - modelMean u ∧
        LambertDigits.Correlation.Interface.lam u - modelMean u ≤ 20 * log (LambertDigits.Correlation.Interface.lam u) ∧
          LambertDigits.Correlation.Interface.lam u / 2 ≤ modelMean u := by
  have hratio := LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))
  filter_upwards [modelMeanMainEstimate, lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1, hratio]
      with u hmain hlam hnu hratio
  change 1 ≤ log (LambertDigits.Correlation.Interface.lam u) at hnu
  have hcut := logLogPrimeCutoffBounds hlam hnu
  have hsmall : log (LambertDigits.Correlation.Interface.lam u) ≤ (1 / 40 : ℝ) * LambertDigits.Correlation.Interface.lam u :=
    (div_le_iff₀ (by linarith : 0 < LambertDigits.Correlation.Interface.lam u)).mp hratio
  obtain ⟨hminus, hplus⟩ := abs_le.mp hmain
  refine ⟨by linarith [hcut.1], by linarith [hcut.2.1], by linarith [hcut.2.1]⟩

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.modelMeanDeviationEventually
