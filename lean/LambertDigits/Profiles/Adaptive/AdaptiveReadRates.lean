import LambertDigits.Profiles.Adaptive.AdaptiveReadMoments

/-! # Both actual read moments through every sufficiently large real scale -/
noncomputable section
open Filter Finset Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages PositiveSource LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Foundations.Entropy
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual common residue mixture is defined eventually.
-/
theorem readScaleEventually {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop,
      2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y := by
  filter_upwards [frameModulusPowerBound hK hs (1 / 8) (by norm_num),
    (sampleScaleTendsto hK hs).eventually_ge_atTop 4] with Y hQ hN
  exact LambertDigits.Arithmetic.Model.two_mul_modulus_le_of_eighth hN hQ

/-- Paper: prop:positive (Proposition F.32), every extended reading position lies in the same full prefix.
-/
theorem extendedReadLengthEventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, (extendedLength B Y : ℝ) + 1 ≤ Y := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop 18,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_sq_div_Y_tendsto.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℝ)] with Y hlam hratio hY
  have hH := initialCutoffLeReserve hB (show 0 ≤ lambda Y by linarith)
  have hL : (extendedLength B Y : ℝ) + 1 ≤
      (LambertDigits.Arithmetic.Model.PaperParameter.LPrime Y : ℝ) + 1 := by
    have hh : extendedLength B Y + 1 ≤ LambertDigits.Arithmetic.Model.PaperParameter.LPrime Y + 1 := by
      change ell Y + initialCutoff B Y + 1 ≤ ell Y + LambertDigits.Arithmetic.Model.PaperParameter.x0 Y + 1
      omega
    exact_mod_cast hh
  have hold := LambertDigits.Arithmetic.Model.PaperParameter.LPrime_add_one_le_two_lambda_sq hlam
  have hsmall := (div_le_iff₀ hY).mp hratio
  linarith

/-- Paper: prop:positive (Proposition F.32), the full-prefix prime mass is at most 2λ eventually.
-/
theorem readPrefixPrimeMassEventually :
    ∀ᶠ Y : ℝ in atTop, primeReciprocalMass (⌊5 * Y⌋₊ : ℝ) ≤ 2 * lambda Y := by
  obtain ⟨C, hC, hM⟩ := exists_abs_primeReciprocalMass_error_le
  filter_upwards [eventually_ge_atTop (5 : ℝ),
    lambda_tendsto.eventually_ge_atTop (C + log 2)] with Y hY hlam
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 < Y := by linarith
  have hX2 : 2 ≤ ⌊5 * Y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hXr : (2 : ℝ) ≤ ⌊5 * Y⌋₊ := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < ⌊5 * Y⌋₊ := by linarith
  have hX1 : (1 : ℝ) < ⌊5 * Y⌋₊ := by linarith
  have hXY : (⌊5 * Y⌋₊ : ℝ) ≤ Y ^ 2 := by
    have hf := Nat.floor_le (show 0 ≤ 5 * Y by positivity)
    nlinarith
  have hlogX : log (⌊5 * Y⌋₊ : ℝ) ≤ 2 * log Y := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using log_le_log hX0 hXY
  have hloglog : log (log (⌊5 * Y⌋₊ : ℝ)) ≤ lambda Y + log 2 := by
    change log (log (⌊5 * Y⌋₊ : ℝ)) ≤ log (log Y) + log 2
    calc
      _ ≤ log (2 * log Y) := log_le_log (log_pos hX1) hlogX
      _ = log (log Y) + log 2 := by
        rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (log_pos hY1).ne']
        ring
  have hh := (abs_le.mp (hM (⌊5 * Y⌋₊ : ℝ) hXr)).2
  linarith

/-- Paper: prop:positive (Proposition F.32), an absolute first-moment constant for both f.
-/
def readFirstMomentConstant : ℝ := 20 * (3 + 16 * exp 9)

/-- Paper: prop:positive (Proposition F.32), positivity of the actual first-moment constant.
-/
theorem readFirstMomentConstantPositive : 0 < readFirstMomentConstant := by
  unfold readFirstMomentConstant
  positivity

/-- Paper: prop:positive (Proposition F.32), both moments on the genuine common arithmetic read source, uniformly over every moving row and position.
-/
theorem readMomentsEventually {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) {f : ℕ → ℕ} (hf : IsFactorCount f) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (frameworkModulus (dilation s Y) : ℝ) ≤ sampleScale s Y,
        ∀ d ∈ LambertDigits.Foundations.Entropy.dilations (dilation s Y), ∀ j : ℕ, j ≤ extendedLength B Y →
          (readSample s Y hN).mean (fun an => (readRemainder f s Y d j an.2 : ℝ) ^ 2) ≤
              Window.remainderMomentConstant * nu Y ^ 2 ∧
          (readSample s Y hN).mean (fun an =>
            (f (readNumber d j an.2) : ℝ) + (readCounter s Y d j an.2 : ℝ)) ≤
              readFirstMomentConstant * lambda Y := by
  filter_upwards [readScaleEventually hK hs, extendedReadLengthEventually hB,
    primeWindowAboveDilation hK hs, Window.remainderScalesEventually,
    nu_tendsto.eventually_ge_atTop 1, lambda_tendsto.eventually_ge_atTop 1,
    readPrefixPrimeMassEventually, eventually_ge_atTop (5 : ℝ)]
      with Y hN hL hP hrest hnu hlam hprime hY
  refine ⟨hN, ?_⟩
  intro d hd j hj
  have hd0 := dilatation_pos hd
  have hdD := dilatation_le hd
  have hhalf : (dilation s Y : ℝ) / 2 < (d : ℝ) := by
    have hh := (mem_Ioc.mp hd).1
    have hn : dilation s Y < 2 * d := by omega
    have hr : (dilation s Y : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hn
    linarith
  have hjr : (j : ℝ) + 1 ≤ Y := by
    have hj' : (j : ℝ) ≤ extendedLength B Y := by exact_mod_cast hj
    linarith
  have hY1 : 1 ≤ Y := by linarith
  constructor
  · have hraw := readRemainderSecondMomentFinite hY1 hN hf hd0 hdD hhalf hjr hP hrest.2.2.1
    apply hraw.trans
    have hσ : primeSubsetMass (Window.omittedPrimes Y) ≤ 21 * nu Y := by
      simpa only [primeSubsetMass, Window.omittedPrimeMass, one_div] using hrest.2.2.2.2
    have hσ0 := primeSubsetMassNonneg (Window.omittedPrimes Y)
    have hσsq := pow_le_pow_left₀ hσ0 hσ 2
    have hνsq : nu Y ≤ nu Y ^ 2 := by nlinarith
    have h1sq : 1 ≤ nu Y ^ 2 := by nlinarith
    have hΩsq := mul_le_mul_of_nonneg_left h1sq (by positivity : 0 ≤ 16 * exp (9 : ℝ))
    unfold Window.remainderMomentConstant
    nlinarith
  · have hraw := readCountPairFirstMomentFinite hY1 hN hf hd0 hdD hhalf hjr hP
    apply hraw.trans
    have hscale := mul_le_mul_of_nonneg_left hlam (by positivity : 0 ≤ 1 + 16 * exp (9 : ℝ))
    unfold readFirstMomentConstant
    nlinarith

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readScaleEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.extendedReadLengthEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readPrefixPrimeMassEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.readMomentsEventually
