import LambertDigits.NumberFields.Binary.TwistedIdeals.NegativeWindow
import LambertDigits.NumberFields.Binary.Distance.Scales

/-! # Absorbing the qualitative case-IV error at the literal paper scales

The modulus and every character are chosen
after one threshold for the original parameter. The resulting prime
window is the actual window used by the distance argument.
-/
noncomputable section
open Filter LambertDigits.Applications.Classical LambertDigits.Resonance.ZeroBlocks LambertDigits.PrimeInputs LambertDigits.NumberFields.Binary.TwistedIdeals
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance

theorem log_lambda_loss_eventually (a b ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      a * Real.log (LambertDigits.Collision.lambda X) + b ≤ ε * LambertDigits.Collision.lambda X := by
  have hlog : Tendsto (fun X : ℝ => Real.log (LambertDigits.Collision.lambda X) / LambertDigits.Collision.lambda X)
      atTop (𝓝 0) := by
    simpa only [LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda,
      LambertDigits.Collision.lambda] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto
  have hinv : Tendsto (fun X : ℝ => (LambertDigits.Collision.lambda X)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp LambertDigits.PrimeInputs.lambda_tendsto
  have hratio : Tendsto (fun X : ℝ =>
      (a * Real.log (LambertDigits.Collision.lambda X) + b) / LambertDigits.Collision.lambda X) atTop (𝓝 0) := by
    convert (hlog.const_mul a).add (hinv.const_mul b) using 1 <;>
      simp [add_div, mul_div_assoc, div_eq_mul_inv] <;> (funext X; ring)
  filter_upwards [hratio.eventually (ge_mem_nhds hε),
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0] with X h hl
  exact (div_le_iff₀ hl).mp h

theorem bounded_modulus_loglog {X : ℝ} (hX : 1 < X) (hl : 1 ≤ LambertDigits.Collision.lambda X)
    {q : ℕ} (hq : 0 < q) (hqX : (q : ℝ) ≤ modulusBound X) :
    Real.log (Real.log (3 * (q : ℝ))) ≤
      Real.log (Real.log 3 + 1) + Real.log (LambertDigits.Collision.lambda X) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 0 < modulusBound X := Real.rpow_pos_of_pos (Real.log_pos hX) _
  have h3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogQ : Real.log (modulusBound X) = (1 / 125 : ℝ) * LambertDigits.Collision.lambda X := by
    rw [modulusBound, Real.log_rpow (Real.log_pos hX)]
    rfl
  have hinner : Real.log (3 * (q : ℝ)) ≤ (Real.log 3 + 1) * LambertDigits.Collision.lambda X := by
    calc
      _ ≤ Real.log (3 * modulusBound X) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 3 + (1 / 125 : ℝ) * LambertDigits.Collision.lambda X := by
        rw [Real.log_mul (by norm_num) hQ.ne', hlogQ]
      _ ≤ _ := by nlinarith [mul_nonneg h3 (sub_nonneg.mpr hl)]
  have hpos : 0 < Real.log (3 * (q : ℝ)) := Real.log_pos (by nlinarith)
  have h := Real.log_le_log hpos hinner
  rwa [Real.log_mul (by positivity) (by linarith : LambertDigits.Collision.lambda X ≠ 0)] at h

theorem allPrimeReciprocal_eq (x : ℝ) :
    activePrimeReciprocalSum Set.univ x = LambertDigits.Arithmetic.Model.primeReciprocal x := by
  simp [activePrimeReciprocalSum, LambertDigits.Arithmetic.Model.primeReciprocal,
    PrimeGapNormality.Prime.mertensPrimeReciprocalSum]

/-- The literal D2b window has a fixed positive multiple of lambda,
uniformly over every permitted, possibly imprimitive, real character. -/
theorem negativeSplitWindow_small_scales (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      ∀ q : ℕ, ∀ hq : NeZero q, (q : ℝ) ≤ modulusBound X →
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] L)) →
      c * LambertDigits.Collision.lambda X ≤
        negativeSplitWindow L χ (modulusBound X) (smallUpperBound X) := by
  obtain ⟨C, Y, hC, hY, hneg⟩ := negativeSplitWindow_uniform_lower_bound L
  obtain ⟨B, hM⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨Z, hZ, hZbound⟩ := hM 1 zero_lt_one
  let d : ℝ := Module.finrank ℚ L
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := L)
  let c : ℝ := 1 / (16 * d)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [small_upper_bound_tendsto.eventually_ge_atTop Y,
    modulus_bound_tendsto.eventually_ge_atTop Z,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
    log_lambda_loss_eventually (C + 1) (C * (1 + Real.log (Real.log 3 + 1)) + |B| + 1) c hc,
    eventually_gt_atTop (1 : ℝ)] with X hUpper hMod hl hLoss hX
  intro q hq hqX χ hχ hnon hnot
  have hlow := hneg q hq χ hχ hnon hnot (modulusBound X) (smallUpperBound X) hqX hUpper
  have hlogq := bounded_modulus_loglog hX hl (NeZero.pos q) hqX
  have hMbound : activePrimeReciprocalSum Set.univ (modulusBound X) ≤
      Real.log (LambertDigits.Collision.lambda X) + |B| + 1 := by
    have h := (abs_le.mp (hZbound (modulusBound X) hMod)).2
    have heq : Real.log (Real.log (modulusBound X)) =
        Real.log (1 / 125 : ℝ) + Real.log (LambertDigits.Collision.lambda X) := by
      rw [modulusBound, Real.log_rpow (Real.log_pos hX)]
      change Real.log ((1 / 125 : ℝ) * LambertDigits.Collision.lambda X) = _
      exact Real.log_mul (by norm_num) (by linarith)
    rw [heq] at h
    rw [allPrimeReciprocal_eq]
    have hsmall : Real.log (1 / 125 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith [le_abs_self B]
  have herr : C * (1 + Real.log (Real.log (3 * (q : ℝ)))) +
      activePrimeReciprocalSum Set.univ (modulusBound X) ≤ c * LambertDigits.Collision.lambda X := by
    have hweighted := mul_le_mul_of_nonneg_left hlogq hC
    nlinarith
  have heq : (1 / (2 * d)) * Real.log (Real.log (smallUpperBound X)) =
      2 * c * LambertDigits.Collision.lambda X := by
    rw [smallUpperBound, log_log_exp_log_rpow hX]
    dsimp [c]
    field_simp
    <;> ring
  change (1 / (2 * d)) * _ - _ - _ ≤ _ at hlow
  rw [heq] at hlow
  linarith

end LambertDigits.NumberFields.Binary.Distance
