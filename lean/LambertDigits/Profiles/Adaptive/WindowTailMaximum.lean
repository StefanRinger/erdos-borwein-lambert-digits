import LambertDigits.Profiles.Adaptive.WindowTailLimit
import LambertDigits.Profiles.Adaptive.WindowSample

/-! # The literal finite band maximum in the common-window lemma -/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: lem:window (Lemma F.31(d)), the exact integer band of the maximum.
-/
def profileBand (Y : ℝ) : Finset ℕ :=
  (Icc 0 ⌊lambda Y + lambda Y ^ (2 / 3 : ℝ)⌋₊).filter
    (fun h => |(h : ℝ) - lambda Y| ≤ lambda Y ^ (2 / 3 : ℝ))

/-- Paper: lem:window (Lemma F.31(d)), exact membership in the printed band.
-/
theorem memProfileBand (Y : ℝ) (h : ℕ) :
    h ∈ profileBand Y ↔ |(h : ℝ) - lambda Y| ≤ lambda Y ^ (2 / 3 : ℝ) := by
  constructor
  · intro hh
    exact (mem_filter.mp hh).2
  · intro hh
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hh⟩
    apply Nat.le_floor
    have := (abs_le.mp hh).2
    linarith

/-- Paper: lem:window (Lemma F.31(d)), the maximum is over a nonempty band
at every sufficiently large scale.
-/
theorem profileBandNonempty {Y : ℝ} (hlam : 1 ≤ lambda Y) :
    (profileBand Y).Nonempty := by
  refine ⟨⌊lambda Y⌋₊, (memProfileBand Y _).mpr ?_⟩
  have hlo : (⌊lambda Y⌋₊ : ℝ) ≤ lambda Y := Nat.floor_le (by linarith)
  have hhi := Nat.lt_floor_add_one (lambda Y)
  have hpow : 1 ≤ lambda Y ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow hlam (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith

/-- Paper: lem:window (Lemma F.31(d)), the actual finite maximum.  Its
irrelevant value on an empty band is set to zero.
-/
def profileBandMaximum (ψ : ℕ → ℤ) (Y : ℝ) : ℝ :=
  if h : (profileBand Y).Nonempty then
    (profileBand Y).sup' h (fun n => |(ψ n : ℝ)|) else 0

/-- Paper: lem:window (Lemma F.31(d)), nonnegativity of the band maximum.
-/
theorem profileBandMaximumNonneg (ψ : ℕ → ℤ) (Y : ℝ) :
    0 ≤ profileBandMaximum ψ Y := by
  unfold profileBandMaximum
  split_ifs with h
  · obtain ⟨n, _hn, heq⟩ := Finset.exists_mem_eq_sup' h (fun n => |(ψ n : ℝ)|)
    rw [heq]
    exact abs_nonneg _
  · exact le_rfl

/-- Paper: lem:window (Lemma F.31(d)), a bound for the actual finite maximum.
-/
theorem profileBandMaximumWeightBound {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hlam : 1 ≤ lambda Y) :
    (1 / (B : ℝ) ^ length B Y) * profileBandMaximum ψ Y ≤ C * exp (-3 * lambda Y) := by
  unfold profileBandMaximum
  rw [dif_pos (profileBandNonempty hlam)]
  obtain ⟨n, hn, heq⟩ := Finset.exists_mem_eq_sup' (profileBandNonempty hlam)
    (fun n => |(ψ n : ℝ)|)
  rw [heq]
  exact profileBandValueBound hC hψ hB hlam ((memProfileBand Y n).mp hn)

/-- Paper: lem:window (Lemma F.31(d)), the literal maximum multiplied by B^-K
tends to zero, with the maximum taken before the scale limit.
-/
theorem profileBandMaximumLimit {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℝ =>
      (1 / (B : ℝ) ^ length B Y) * profileBandMaximum ψ Y) atTop (𝓝 0) := by
  have hz : Tendsto (fun Y => C * exp (-3 * lambda Y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_mul C
  apply squeeze_zero' _ _ hz
  · exact Eventually.of_forall fun Y =>
      mul_nonneg (by positivity) (profileBandMaximumNonneg ψ Y)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1] with Y hlam
    exact profileBandMaximumWeightBound hC hψ hB hlam

/-- Paper: lem:window (Lemma F.31(d)), the exact same source expectation as
the finite sample used in parts (a)--(c).
-/
theorem sourceAverageEqSample {Y : ℝ} (hY : 2 ≤ Y) (F : ℕ → ℝ) :
    sourceAverage Y F = (sourceSample Y hY).mean F := by
  rw [sourceAverageEqWeighted]
  rfl

/-- Paper: lem:window (Lemma F.31(d)), both literal assertions.
-/
theorem windowTailAndMaximumDecay {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℝ => profileTailMean B f ψ Y (length B Y)) atTop (𝓝 0) ∧
    Tendsto (fun Y : ℝ =>
      (1 / (B : ℝ) ^ length B Y) * profileBandMaximum ψ Y) atTop (𝓝 0) :=
  ⟨profileTailWindowLimit hf hC hψ hB, profileBandMaximumLimit hC hψ hB⟩

/-- Paper: lem:window (Lemma F.31(d)) and app:profile-comparison (Appendix F.10.1).
The proved root-window growth theorem supplies the global coefficient majorant.
-/
theorem regularProfileWindowDecay {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} (hψ : RegularProfile ψ) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y : ℝ => profileTailMean B f ψ Y (length B Y)) atTop (𝓝 0) ∧
    Tendsto (fun Y : ℝ =>
      (1 / (B : ℝ) ^ length B Y) * profileBandMaximum ψ Y) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hψ.exponentialGrowth
  exact windowTailAndMaximumDecay hf hC.le hbound hB

end LambertDigits.Profiles.Adaptive.Window

#print axioms LambertDigits.Profiles.Adaptive.Window.memProfileBand
#print axioms LambertDigits.Profiles.Adaptive.Window.profileBandNonempty
#print axioms LambertDigits.Profiles.Adaptive.Window.profileBandMaximumNonneg
#print axioms LambertDigits.Profiles.Adaptive.Window.profileBandMaximumWeightBound
#print axioms LambertDigits.Profiles.Adaptive.Window.profileBandMaximumLimit
#print axioms LambertDigits.Profiles.Adaptive.Window.sourceAverageEqSample
#print axioms LambertDigits.Profiles.Adaptive.Window.windowTailAndMaximumDecay
#print axioms LambertDigits.Profiles.Adaptive.Window.regularProfileWindowDecay
