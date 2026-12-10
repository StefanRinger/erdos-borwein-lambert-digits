import LambertDigits.Profiles.Adaptive.AdaptiveRemainderAPFinite

/-! # The omitted prime mass and boundary error at the actual adaptive scale -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.Remainder
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual window lies below the original-source cutoff 3N.
-/
theorem primeWindowBelowTriple (s : ℕ → ℝ) {Y : ℝ}
    (hY : 1 ≤ Y) (hlam : 1 ≤ lambda Y) :
    primeWindow s Y ⊆ Nat.primesLE ⌊3 * sampleScale s Y⌋₊ := by
  have hN : 1 ≤ sampleScale s Y := hY.trans (scaleLeSample s (by linarith))
  have hNp : 0 < sampleScale s Y := by linarith
  have hupper : primeUpper s Y ≤ sampleScale s Y := by
    have h := Real.exp_le_exp.mpr
      (div_le_self (log_nonneg hN) (one_le_pow₀ hlam : 1 ≤ lambda Y ^ 4))
    simpa only [primeUpper, exp_log hNp] using h
  intro p hp
  have hp' := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  refine Nat.mem_primesLE.mpr ⟨?_, hp'.2⟩
  apply Nat.le_floor
  have hpU : (p : ℝ) ≤ primeUpper s Y :=
    (show (p : ℝ) ≤ (⌊primeUpper s Y⌋₊ : ℝ) by exact_mod_cast hp'.1).trans
      (Nat.floor_le (exp_pos _).le)
  exact (hpU.trans hupper).trans (by linarith)

/-- Paper: prop:positive (Proposition F.32), the actual omitted mass is the exact total-minus-window mass.
-/
theorem omittedMassEq {s : ℕ → ℝ} {Y : ℝ}
    (hsub : primeWindow s Y ⊆ Nat.primesLE ⌊3 * sampleScale s Y⌋₊) :
    primeSubsetMass (omittedPrimesBelow (primeWindow s Y) (3 * sampleScale s Y)) =
      primeReciprocalMass (3 * sampleScale s Y) - poissonMean s Y := by
  simpa only [primeSubsetMass, omittedPrimesBelow, primeReciprocalMass_eq_sum,
    poissonMean, one_div] using
    Finset.sum_sdiff_eq_sub (f := fun p : ℕ => (p : ℝ)⁻¹) hsub

/-- Paper: prop:positive (Proposition F.32), the true omitted reciprocal-prime mass is uniformly O(nu).
-/
theorem omittedMassEventually {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      primeSubsetMass (omittedPrimesBelow (primeWindow s Y) (3 * sampleScale s Y)) ≤
        22 * nu Y := by
  obtain ⟨C, hC1, hC⟩ := exists_abs_primeReciprocalMass_error_le
  filter_upwards [poissonMeanDeviation hK hs, logLogSampleBounds hK hs,
    (sampleScaleTendsto hK hs).eventually_ge_atTop 3,
    nu_tendsto.eventually_ge_atTop C, nu_tendsto.eventually_ge_atTop (2 * log 2),
    lambda_tendsto.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with Y hmu hlog hN hνC hν2 hlam hY
  have hNp : 0 < sampleScale s Y := by linarith
  have hlogNp : 0 < log (sampleScale s Y) := log_pos (by linarith)
  have hlog3 : log (3 * sampleScale s Y) ≤ 2 * log (sampleScale s Y) := by
    have hpow : 3 * sampleScale s Y ≤ (sampleScale s Y)^2 := by nlinarith
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) hpow
  have hloglog : log (log (3 * sampleScale s Y)) ≤
      log 2 + log (log (sampleScale s Y)) := by
    have h := log_le_log (log_pos (by linarith : 1 < 3 * sampleScale s Y)) hlog3
    simpa only [log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogNp.ne'] using h
  have hmertens := (abs_le.mp (hC (3 * sampleScale s Y) (by linarith))).2
  have hmulow := (abs_le.mp hmu).1
  rw [omittedMassEq (primeWindowBelowTriple s hY hlam)]
  linarith [hlog.2]

/-- Paper: prop:positive (Proposition F.32), the true modulus contributes a vanishing AP boundary error.
-/
theorem frameModulusDivSqrtTendsto {ψ : ℕ → ℤ} {Nψ : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ Nψ c Γ s) (hs : SpreadDiverges s) :
    Tendsto (fun Y => (frameworkModulus (dilation s Y) : ℝ) / sqrt (sampleScale s Y))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y => (sampleScale s Y)^(-(1/4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
      (sampleScaleTendsto hK hs)
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall (fun Y => div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _))
  · filter_upwards [frameModulusPowerBound hK hs (1/4) (by norm_num),
      (sampleScaleTendsto hK hs).eventually_gt_atTop 0] with Y hQ hN
    calc
      _ ≤ (sampleScale s Y)^(1/4 : ℝ) / sqrt (sampleScale s Y) :=
        div_le_div_of_nonneg_right hQ (sqrt_nonneg _)
      _ = (sampleScale s Y)^(-(1/4 : ℝ)) := by
        rw [sqrt_eq_rpow, ← Real.rpow_sub hN]
        congr 1
        norm_num

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.primeWindowBelowTriple
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.omittedMassEq
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.omittedMassEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.frameModulusDivSqrtTendsto
