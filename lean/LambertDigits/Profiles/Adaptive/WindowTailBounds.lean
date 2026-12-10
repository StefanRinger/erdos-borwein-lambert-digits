import LambertDigits.Profiles.Adaptive.WindowSource

/-! # The uniform profile-band estimate in the common window

The geometric weight is attached to the literal cutoff
`ceil(5 * log(log Y) / log B)`.  All profile arguments in the band are
controlled at once, before taking a maximum or a scale limit.
-/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive.Window
open LambertDigits.Arithmetic.Model.PaperParameter

/-- Paper: lem:window (Lemma F.31(d)), the exact geometric reserve.
-/
theorem cutoffWeightBound {B : ℕ} (hB : 2 ≤ B) (Y : ℝ) :
    1 / (B : ℝ) ^ length B Y ≤ exp (-5 * lambda Y) := by
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := lt_trans zero_lt_one hB1
  have hlog : 0 < log (B : ℝ) := log_pos hB1
  have hceil : 5 * lambda Y / log (B : ℝ) ≤ (length B Y : ℝ) :=
    Nat.le_ceil _
  have hpower : exp (5 * lambda Y) ≤ (B : ℝ) ^ length B Y := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB0]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hlog).mp hceil
    nlinarith
  calc
    _ ≤ 1 / exp (5 * lambda Y) := one_div_le_one_div_of_le (exp_pos _) hpower
    _ = _ := by rw [show -5 * lambda Y = -(5 * lambda Y) by ring, exp_neg]; simp

/-- Paper: lem:window (Lemma F.31(d)), the exponential envelope on the whole band.
-/
theorem twoPowBandBound {Y : ℝ} (hlam : 1 ≤ lambda Y) {h : ℕ}
    (hh : |(h : ℝ) - lambda Y| ≤ (lambda Y) ^ (2 / 3 : ℝ)) :
    (2 : ℝ) ^ h ≤ exp (2 * lambda Y) := by
  have hpow : (lambda Y) ^ (2 / 3 : ℝ) ≤ lambda Y :=
    Real.rpow_le_self_of_one_le hlam (by norm_num)
  have hhle : (h : ℝ) ≤ 2 * lambda Y := by
    have := (abs_le.mp hh).2
    linarith
  have hlog : log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  linarith

/-- Paper: lem:window (Lemma F.31(d)), a single bound for every profile value
in the band.  No monotonicity of the profile is needed.
-/
theorem profileBandValueBound {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) {Y : ℝ} (hlam : 1 ≤ lambda Y)
    {h : ℕ} (hh : |(h : ℝ) - lambda Y| ≤ (lambda Y) ^ (2 / 3 : ℝ)) :
    (1 / (B : ℝ) ^ length B Y) * |(ψ h : ℝ)| ≤ C * exp (-3 * lambda Y) := by
  have hp := (hψ h).trans (mul_le_mul_of_nonneg_left (twoPowBandBound hlam hh) hC)
  calc
    _ ≤ exp (-5 * lambda Y) * (C * exp (2 * lambda Y)) :=
      mul_le_mul (cutoffWeightBound hB Y) hp (abs_nonneg _) (exp_pos _).le
    _ = C * exp (-3 * lambda Y) := by
      rw [show exp (-5 * lambda Y) * (C * exp (2 * lambda Y)) =
        C * (exp (-5 * lambda Y) * exp (2 * lambda Y)) by ring, ← exp_add]
      congr 2
      ring

/-- Paper: lem:window (Lemma F.31(d)), the band-maximum assertion in its
stronger uniform epsilon form.  The integer argument is not fixed first.
-/
theorem profileBandValuesUniformSmall {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ h : ℕ,
      |(h : ℝ) - lambda Y| ≤ (lambda Y) ^ (2 / 3 : ℝ) →
        (1 / (B : ℝ) ^ length B Y) * |(ψ h : ℝ)| < ε := by
  have hz : Tendsto (fun Y => C * exp (-3 * lambda Y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_mul C
  intro ε hε
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    (tendsto_order.mp hz).2 ε hε] with Y hlam hsmall h hh
  exact (profileBandValueBound hC hψ hB hlam hh).trans_lt hsmall

end LambertDigits.Profiles.Adaptive.Window

#print axioms LambertDigits.Profiles.Adaptive.Window.cutoffWeightBound
#print axioms LambertDigits.Profiles.Adaptive.Window.twoPowBandBound
#print axioms LambertDigits.Profiles.Adaptive.Window.profileBandValueBound
#print axioms LambertDigits.Profiles.Adaptive.Window.profileBandValuesUniformSmall
