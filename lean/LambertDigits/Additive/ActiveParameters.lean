import LambertDigits.Normality.Divergence.Class
import LambertDigits.Arithmetic.Model.ModulusBounds

/-! # The literal active parameters for bounded additive prime values

The active scale is exactly the reciprocal sum of the active primes.
No initial constant and no artificial multiplicative datum is introduced.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active primes. -/
def primeSet (w : ℕ → ℕ) : Set ℕ := {p | p.Prime ∧ w p ≠ 0}

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exactly ψ_w(Y). -/
def activeScale (w : ℕ → ℕ) (Y : ℝ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum (primeSet w) Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), log ξ. -/
def logScale (w : ℕ → ℕ) (Y : ℝ) : ℝ := Real.log (activeScale w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal dilation cutoff. -/
def dilation (w : ℕ → ℕ) (Y : ℝ) : ℕ :=
  ⌊Real.exp (Real.sqrt (logScale w Y))⌋₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual sample N=DY. -/
def sampleScale (w : ℕ → ℕ) (Y : ℝ) : ℝ := (dilation w Y : ℝ) * Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the truncated-value margin. -/
def margin (w : ℕ → ℕ) (C : ℝ) (Y : ℝ) : ℕ :=
  ⌈(8 * C + 8) * activeScale w Y⌉₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the phase-compatible word length. -/
def wordLength (w : ℕ → ℕ) (C : ℝ) (g : ℕ) (Y : ℝ) : ℕ :=
  margin w C Y + g * ⌊activeScale w Y ^ 2 / (g : ℝ)⌋₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the rounded small-prime cutoff. -/
def primeCutoff (w : ℕ → ℕ) (Y : ℝ) : ℕ := ⌈activeScale w Y ^ 12⌉₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the saturated modulus exponent. -/
def modulusExponent (w : ℕ → ℕ) (Y : ℝ) (p : ℕ) : ℕ :=
  ⌈30 * logScale w Y / Real.log p⌉₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the saturated modulus of the paper. -/
def modulus (w : ℕ → ℕ) (Y : ℝ) : ℕ :=
  ∏ p ∈ (primeCutoff w Y).primesLE, p ^ modulusExponent w Y p

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual upper window endpoint. -/
def windowUpper (w : ℕ → ℕ) (Y : ℝ) : ℝ :=
  sampleScale w Y ^ ((activeScale w Y ^ 4)⁻¹)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the logarithmic square cap. -/
def cap (w : ℕ → ℕ) (Y : ℝ) : ℕ := ⌈logScale w Y ^ 2⌉₊

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), all literal source offsets. -/
def offsets (w : ℕ → ℕ) (C : ℝ) (g : ℕ) (Y : ℝ) : Finset ℕ :=
  Finset.range (dilation w Y * (wordLength w C g Y + margin w C Y + 1) + 1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), nonnegative active mass at every real scale. -/
theorem activeScaleNonneg (w : ℕ → ℕ) (Y : ℝ) : 0 ≤ activeScale w Y := by
  unfold activeScale LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), divergence on every real scale. -/
theorem activeScaleTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (activeScale w) atTop atTop := hdiv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), logarithmic active growth. -/
theorem logScaleTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (logScale w) atTop atTop :=
  Real.tendsto_log_atTop.comp (activeScaleTendsto hdiv)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), positive dilation at all scales. -/
theorem dilationPos (w : ℕ → ℕ) (Y : ℝ) : 0 < dilation w Y := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual dilation tends to infinity. -/
theorem dilationTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (dilation w) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp (logScaleTendsto hdiv)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), actual sample growth. -/
theorem sampleScaleTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    Tendsto (sampleScale w) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (dilationTendsto hdiv)).atTop_mul_atTop₀ tendsto_id

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the sample contains the output scale. -/
theorem outputScaleLeSample {w : ℕ → ℕ} {Y : ℝ} (hY : 0 ≤ Y) :
    Y ≤ sampleScale w Y := by
  have hD : (1 : ℝ) ≤ dilation w Y := by exact_mod_cast dilationPos w Y
  simpa only [sampleScale,one_mul] using mul_le_mul_of_nonneg_right hD hY

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), positive actual samples. -/
theorem sampleScalePos {w : ℕ → ℕ} {Y : ℝ} (hY : 0 < Y) :
    0 < sampleScale w Y := hY.trans_le (outputScaleLeSample hY.le)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), dilation grows more slowly than ξ. -/
theorem dilationLeActiveScale {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w)) :
    ∀ᶠ Y : ℝ in atTop, (dilation w Y : ℝ) ≤ activeScale w Y := by
  filter_upwards [(logScaleTendsto hdiv).eventually_ge_atTop 1,
    (activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hν hξ
  calc
    (dilation w Y : ℝ) ≤ Real.exp (Real.sqrt (logScale w Y)) :=
      Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (logScale w Y) :=
      Real.exp_le_exp.mpr (Real.sqrt_le_self_iff.mpr (Or.inr hν))
    _ = activeScale w Y := Real.exp_log hξ

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact retained length. -/
theorem wordLengthSubMargin (w : ℕ → ℕ) (C : ℝ) (g : ℕ) (Y : ℝ) :
    wordLength w C g Y - margin w C Y =
      g * ⌊activeScale w Y ^ 2 / (g : ℝ)⌋₊ := by
  simp only [wordLength,Nat.add_sub_cancel_left]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact divisibility by the phase modulus. -/
theorem phaseLengthDivisible (w : ℕ → ℕ) (C : ℝ) (g : ℕ) (Y : ℝ) :
    g ∣ wordLength w C g Y - margin w C Y := by
  rw [wordLengthSubMargin]
  exact dvd_mul_right g _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the boundary is negligible relative to ξ squared. -/
theorem marginOverSquareTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y : ℝ => (margin w C Y : ℝ) / activeScale w Y ^ 2)
      atTop (𝓝 0) := by
  have hm : Tendsto (fun Y : ℝ => (margin w C Y : ℝ) / activeScale w Y)
      atTop (𝓝 (8*C+8)) :=
    tendsto_nat_ceil_mul_div_atTop (by linarith : 0 ≤ 8*C+8) |>.comp (activeScaleTendsto hdiv)
  have hi := (activeScaleTendsto hdiv).const_div_atTop (1 : ℝ)
  have h := hm.mul hi
  simp only [mul_zero] at h
  apply h.congr
  intro Y
  simp only [pow_two,div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), rounding to whole phase blocks preserves the leading length. -/
theorem phaseLengthOverSquareTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    (C : ℝ) {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ =>
      ((wordLength w C g Y - margin w C Y : ℕ) : ℝ) / activeScale w Y ^ 2)
      atTop (𝓝 1) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hsq := ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
    (activeScaleTendsto hdiv)).atTop_div_const hg0
  have h := tendsto_nat_floor_div_atTop.comp hsq
  apply h.congr
  intro Y
  rw [wordLengthSubMargin,Nat.cast_mul]
  dsimp only [Function.comp_apply]
  rw [div_div_eq_mul_div]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full length is asymptotic to ξ squared. -/
theorem wordLengthOverSquareTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => (wordLength w C g Y : ℝ) / activeScale w Y ^ 2)
      atTop (𝓝 1) := by
  have h := (marginOverSquareTendsto hdiv hC).add
    (phaseLengthOverSquareTendsto hdiv C hg)
  simp only [zero_add] at h
  apply h.congr
  intro Y
  rw [wordLengthSubMargin]
  simp only [wordLength,Nat.cast_add,Nat.cast_mul,add_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal boundary-to-length ratio tends to zero. -/
theorem marginOverLengthTendsto {w : ℕ → ℕ}
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ} (hg : 0 < g) :
    Tendsto (fun Y : ℝ => (margin w C Y : ℝ) / wordLength w C g Y)
      atTop (𝓝 0) := by
  have h := (marginOverSquareTendsto hdiv hC).div
    (wordLengthOverSquareTendsto hdiv hC hg) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [(activeScaleTendsto hdiv).eventually_gt_atTop 0] with Y hξ
  change (margin w C Y : ℝ) / activeScale w Y ^ 2 /
    ((wordLength w C g Y : ℝ) / activeScale w Y ^ 2) =
      (margin w C Y : ℝ) / wordLength w C g Y
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hξ.ne')]

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.dilationTendsto
#print axioms LambertDigits.Additive.Active.phaseLengthDivisible
#print axioms LambertDigits.Additive.Active.marginOverLengthTendsto
