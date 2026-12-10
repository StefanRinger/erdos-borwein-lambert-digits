import LambertDigits.Additive.ArcFourierPairs
import LambertDigits.Additive.ConstantPrimeCorrelation
import LambertDigits.Correlation.Natural.PlusCollision

/-! # The uniform natural high-frequency bound on all c arcs -/
noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), integer
translation leaves the exact AS distance condition unchanged. -/
theorem integerShiftDistance {δ v : ℝ} (h : distanceOfIntegers δ v) (j : ℤ) :
    distanceOfIntegers δ ((j : ℝ)+v) := by
  intro k
  have hh := h (k-j)
  simp only [Int.cast_sub] at hh
  convert hh using 1 <;> congr 1 <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
average over all c actual arc-source means preserves a uniform norm bound. -/
theorem arcSourceMeanNormLe (f : ℕ → ℕ) {c : ℕ} (hc : 0<c) (b : ℕ) (u v B : ℝ)
    (h : ∀ j : Fin c,
      ‖plusPhasesMeanF f (((j.val : ℝ)+v)/(c : ℝ)) b u‖≤B) :
    ‖arcSourceMean f c b u v‖≤B := by
  have hcR : (0 : ℝ)<c := by exact_mod_cast hc
  rw [arcSourceMeanEq,norm_mul]
  have hn : ‖(1/(c : ℂ))‖=1/(c : ℝ) := by simp
  rw [hn]
  calc
    _ ≤ (1/(c : ℝ))*∑ j : Fin c,
        ‖plusPhasesMeanF f (((j.val : ℝ)+v)/(c : ℝ)) b u‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1/(c : ℝ))*∑ _j : Fin c,B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj => h j)) (by positivity)
    _ = B := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
genuine high c-arc contribution has the same pointwise H·B bound as
the single-arc case, with no discarded rational frequency arcs. -/
theorem arcHighContributionBound (f : ℕ → ℕ) {c : ℕ} (hc : 0<c)
    {X u B : ℝ} (hlambda : 0<lambda X) (hB : 0≤B)
    (hCorr : ∀ θ : ℝ, distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) ((c : ℝ)*θ) →
      ∀ b ∈ Icc 1 (LambertDigits.Collision.H X), ‖fCorrelation f θ (b : ℤ) u‖≤B) :
    ‖arcHighContribution f c X u‖≤(LambertDigits.Collision.H X : ℝ)*B := by
  have hcR : (c : ℝ)≠0 := by exact_mod_cast hc.ne'
  have hb (b : ℕ) (hb : b∈Icc 1 (LambertDigits.Collision.H X)) :
      ‖∫ v, (highWeight X v : ℂ)*arcSourceMean f c b u v ∂frequencyMass‖≤B := by
    have he := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun v => (highWeight X v : ℂ)*arcSourceMean f c b u v) (C := B)
    rw [frequency_mass_real_univ,mul_one] at he
    apply he
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
      (s := Set.Icc (-1/2 : ℝ) (1/2))] with v hv
    by_cases hz : highWeight X v=0
    · simpa only [hz,Complex.ofReal_zero,zero_mul,norm_zero] using hB
    · have hd := high_weight_support hlambda (abs_le.mpr ⟨by linarith [hv.1],hv.2⟩) hz
      have hmean : ‖arcSourceMean f c b u v‖≤B := by
        apply arcSourceMeanNormLe f hc b u v B
        intro j
        rw [plus_phases_mean_f_eq_correlation,norm_mul,norm_ePhase,one_mul]
        apply hCorr _ _ b hb
        have heq : (c : ℝ)*(((j.val : ℝ)+v)/(c : ℝ))=((j.val : ℤ) : ℝ)+v := by
          push_cast
          field_simp
        rw [heq]
        exact integerShiftDistance hd (j.val : ℤ)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (high_weight_nonneg X v)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X v)).trans hmean
  unfold arcHighContribution
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum hb)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
closed natural AS input makes all c-arc high frequencies vanish through
every real source scale, uniformly on the full square-root window. -/
theorem constantPrimeHighFrequencyUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ c : ℕ, 0<c → ∀ f : ℕ → ℕ, additive f →
      (∀ p : ℕ, p.Prime → f p=c) →
      ∀ u : ℝ, Real.sqrt X≤u → u≤X → ‖arcHighContribution f c X u‖≤ε := by
  obtain ⟨a,C,ha,hC,hcorr⟩ := constantPrimePairCorrelationUniform hAS
  have hlim : Tendsto (fun X => (LambertDigits.Collision.H X : ℝ)*
      (C*Real.exp (-a*Real.sqrt (lambda X)))) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_assoc,mul_left_comm,mul_comm] using
      (H_mul_exp_sqrt_tendsto ha).const_mul C
  filter_upwards [hcorr,lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (ge_mem_nhds hε)] with X hX hlambda herr c hc f hf hfp u hu huX
  apply (arcHighContributionBound f hc hlambda (mul_nonneg hC.le (Real.exp_pos _).le) ?_).trans herr
  intro θ hθ b hb
  obtain ⟨hb1,hbH⟩ := mem_Icc.mp hb
  have hb0 : (b : ℤ)≠0 := by exact_mod_cast (show b≠0 by omega)
  have hbR : |((b : ℤ) : ℝ)|≤LambertDigits.Collision.H X := by
    simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ)≤b)] using
      (Nat.cast_le.mpr hbH : (b : ℝ)≤LambertDigits.Collision.H X)
  exact hX c f hf hfp θ hθ b hb0 hbR u hu huX

end LambertDigits.Additive
#print axioms LambertDigits.Additive.arcHighContributionBound
#print axioms LambertDigits.Additive.constantPrimeHighFrequencyUniform
