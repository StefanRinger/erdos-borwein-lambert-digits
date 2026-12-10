import LambertDigits.Foundations.Canonical.Binary.EncodingClassesImport

/-!
# High frequencies with separately chosen source gaps and Fourier targets

After exact divisibility of a proxy collision, its Fourier target is the
integer quotient while its source gap is unchanged. The already proved
Fubini inequality applies to this precise arrangement. No new frequency
exclusion and no additional major-arc hypothesis is introduced.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyHighFrequency
open LambertDigits.Collision FiniteEncoding ProgressionIntegrability

def highSum (g₁ g₂ : ℝ → ℕ → ℂ) (W : ℕ) (ξ : ℤ)
    (X u : ℝ) (S : Finset ℕ) (gap : ℕ → ℕ) : ℂ :=
  ∑ q ∈ S, ∫ θ, highFactor X q θ *
    normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u ∂frequencyMass

theorem highSum_log_le
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    (W : ℕ) (ξ : ℤ) (S : Finset ℕ) (gap : ℕ → ℕ)
    {X B : ℝ} (hX : 1 < X) (hLambda : 0 < lambda X) (hB : 0 ≤ B)
    (hImport : ∀ θ : ℝ,
      distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ q ∈ S, logarithmicMean
        (fun u => ‖normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u‖) X ≤ B) :
    logarithmicMean (fun u => ‖highSum g₁ g₂ W ξ X u S gap‖) X ≤
      (S.card : ℝ) * B := by
  let f : ℕ → ℝ → ℝ → ℂ := fun q θ u =>
    (highFactor X q θ * normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u) /
      (u : ℂ)
  have hf (q : ℕ) : Integrable (Function.uncurry (f q))
      (frequencyMass.prod (scalesMass X)) :=
    integrable_weighted_correlation_fixed_prod g₁ g₂ h₁ h₂ hb₁ hb₂
      (highFactor X q) (high_factor_continuous X q).measurable
      (fun θ => (norm_high_factor X q θ).le.trans (high_weight_le_one X θ))
      W ξ 0 (gap q : ℤ) hX.le
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hinner (q : ℕ) (hq : q ∈ S) :
      ∀ᵐ θ ∂frequencyMass, (∫ u, ‖f q θ u‖ ∂scalesMass X) ≤ B * Real.log X := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    by_cases hz : highWeight X θ = 0
    · simpa [f, highFactor, hz] using mul_nonneg hB hlog.le
    · have hd : distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ :=
        high_weight_support hLambda (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩) hz
      have hi := integrable_normalized_correlation_fixed_div (g₁ θ) (g₂ θ)
        (hb₁ θ) (hb₂ θ) W ξ 0 (gap q : ℤ) hX.le
      calc
        _ ≤ ∫ u, ‖normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u /
              (u : ℂ)‖ ∂scalesMass X := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hi.norm
          exact Filter.Eventually.of_forall fun u => by
            simp only [f, mul_div_assoc, norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _)
              ((norm_high_factor X q θ).le.trans (high_weight_le_one X θ))
        _ = logarithmicMean
            (fun u => ‖normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap q : ℤ) u‖) X *
              Real.log X := correlation_fixed_norm_integral_eq _ _ W ξ 0 (gap q : ℤ) hX
        _ ≤ B * Real.log X := mul_le_mul_of_nonneg_right (hImport θ hd q hq) hlog.le
  have htotal := integral_norm_sum_frequency_le S f (fun q _ => hf q) hinner
  rw [frequency_mass_real_univ, mul_one] at htotal
  have heq : (∫ u, ‖∑ q ∈ S, ∫ θ, f q θ u ∂frequencyMass‖ ∂scalesMass X) =
      ∫ u in Set.Icc (Real.sqrt X) X, ‖highSum g₁ g₂ W ξ X u S gap‖ / u := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu0 : 0 < u := lt_of_lt_of_le
      (lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr hX.le)) hu.1
    simp only [f, integral_div, ← sum_div, highSum, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  rw [heq] at htotal
  unfold logarithmicMean
  exact (div_le_iff₀ hlog).mpr (by simpa only [mul_assoc] using htotal)

theorem highSum_tendsto_of_import_bound
    (g₁ g₂ : ℝ → ℕ → ℂ)
    (h₁ : ∀ n, Measurable (fun θ => g₁ θ n))
    (h₂ : ∀ n, Measurable (fun θ => g₂ θ n))
    (hb₁ : ∀ θ n, ‖g₁ θ n‖ ≤ 1) (hb₂ : ∀ θ n, ‖g₂ θ n‖ ≤ 1)
    (W : ℕ) (ξ : ℤ) (S : ℝ → Finset ℕ) (gap : ℝ → ℕ → ℕ)
    (hcard : ∀ᶠ X : ℝ in atTop, (S X).card ≤ H X)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hImport : ∀ᶠ X : ℝ in atTop,
      ∀ θ : ℝ, distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ →
      ∀ q ∈ S X, logarithmicMean
        (fun u => ‖normalizedCorrelation (g₁ θ) (g₂ θ) W ξ 0 (gap X q : ℤ) u‖) X ≤
          C * Real.exp (-a * Real.sqrt (lambda X))) :
    Tendsto (fun X => logarithmicMean
      (fun u => ‖highSum g₁ g₂ W ξ X u (S X) (gap X)‖) X) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact logarithmic_mean_norm_nonneg _ hX
  · filter_upwards [hImport, hcard, eventually_ge_atTop (2 : ℝ),
      lambda_tendsto.eventually_ge_atTop 1] with X hI hcardX hX hl
    have he := highSum_log_le g₁ g₂ h₁ h₂ hb₁ hb₂ W ξ (S X) (gap X)
      (by linarith) (by linarith) (mul_nonneg hC.le (Real.exp_pos _).le) hI
    exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardX)
      (mul_nonneg hC.le (Real.exp_pos _).le))
  · simpa only [mul_zero, mul_assoc, mul_left_comm, mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C

theorem finiteClasses_highSum_tendsto (hImport : correlationImport)
    {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (hW : 0 < W)
    (S : ℝ → Finset ℕ) (gap : ℝ → ℕ → ℕ)
    (hcard : ∀ᶠ X : ℝ in atTop, (S X).card ≤ H X)
    (hgap : ∀ᶠ X : ℝ in atTop, ∀ q ∈ S X, 1 ≤ gap X q ∧ gap X q ≤ H X) :
    Tendsto (fun X => logarithmicMean (fun u =>
      ‖highSum (fun θ => codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂)
        W ξ X u (S X) (gap X)‖) X) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hcode⟩ := correlation_import_finite_classes hImport
  apply highSum_tendsto_of_import_bound
    (fun θ => codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂)
    (fun n => ((continuous_codeMarkTest tags a₁ n).comp continuous_neg).measurable)
    (fun n => (continuous_codeMarkTest tags a₂ n).measurable)
    (fun θ n => codeMarkTest_bound tags a₁ (-θ) n)
    (fun θ n => codeMarkTest_bound tags a₂ θ n)
    W ξ S gap hcard ha hC
  filter_upwards [hcode sites W ξ hW, hgap] with X hX hg
  intro θ hθ q hq
  exact hX S₀ k c R inferInstance tags a₁ a₂ θ hθ (gap X q) (hg q hq).1 (hg q hq).2

/-- The binary resonance has source gap `t*q` and target `q`; this is the
actual high-frequency sum after the exact divisibility reduction. -/
theorem binary_finiteClasses_highSum_tendsto (hImport : correlationImport)
    {sites S₀ : Finset ℕ} {k c R : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (a₁ a₂ : (ZMod (c ^ R))ˣ) (W : ℕ) (ξ : ℤ) (hW : 0 < W)
    (t : ℕ) (ht : 0 < t) :
    Tendsto (fun X => logarithmicMean (fun u =>
      ‖highSum (fun θ => codeMarkTest tags a₁ (-θ)) (codeMarkTest tags a₂)
        W ξ X u (Icc 1 (H X / t)) (fun q => t * q)‖) X) atTop (𝓝 0) := by
  apply finiteClasses_highSum_tendsto hImport tags a₁ a₂ W ξ hW
  · exact Filter.Eventually.of_forall fun X => by
      simpa using Nat.div_le_self (H X) t
  · exact Filter.Eventually.of_forall fun X q hq => by
      have hq' := mem_Icc.mp hq
      exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt ht)
        (Nat.ne_of_gt hq'.1)), (Nat.mul_le_mul_left t hq'.2).trans (Nat.mul_div_le _ _)⟩

#print axioms highSum_log_le
#print axioms finiteClasses_highSum_tendsto
#print axioms binary_finiteClasses_highSum_tendsto

end LambertDigits.Binary.ProxyHighFrequency
