import LambertDigits.Additive.TwoFrequencyFourier
import LambertDigits.Additive.NaturalCorrelation

/-! # The arbitrary-second-factor AS input for the genuine two-frequency integral -/
noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), both frequencies
remain present in the actual shifted source correlation. -/
theorem twoFrequencySourceMeanEqCorrelation (b k l : ℕ) (u θ φ : ℝ) :
    twoFrequencySourceMean b k l u θ φ =
      (ePhase (-θ*(k : ℝ))*ePhase (-φ*(l : ℝ)))*
        normalizedCorrelation (omegaTest θ) (omegaTest φ) 1 0 0 b u := by
  unfold twoFrequencySourceMean
  rw [normalized_correlation_w1,mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0<n := by have hi := (mem_Ioc.mp hn).1; omega
  have hnb0 : 0<n+b := by omega
  rw [add_zero,←Nat.cast_add,integer_valued_extension_nat hn0,
    integer_valued_extension_nat hnb0]
  simp only [omegaTest,←ePhase_add]
  congr 1
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), interchange
of the two multiplicative factors is exact, with both shifts retained. -/
theorem twoFrequencyCorrelationSwap (b : ℕ) (u θ φ : ℝ) :
    normalizedCorrelation (omegaTest θ) (omegaTest φ) 1 0 0 b u =
      normalizedCorrelation (omegaTest φ) (omegaTest θ) 1 0 b 0 u := by
  simp only [normalized_correlation_w1]
  congr 1
  exact sum_congr rfl (fun n hn => mul_comm _ _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), AS controls
the true two-frequency character whenever either frequency is high.
The second multiplicative function is arbitrary in the AS invocation. -/
theorem twoFrequencySourceHighUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃a C : ℝ, 0<a ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop,
      ∀b k l : ℕ, 0<b → (b : ℝ)≤Real.exp (a*Real.sqrt (lambda X)) →
      ∀u : ℝ, Real.sqrt X≤u → u≤X → ∀θ φ : ℝ,
      (distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) θ ∨
        distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) φ) →
      ‖twoFrequencySourceMean b k l u θ φ‖≤C*Real.exp (-a*Real.sqrt (lambda X)) := by
  obtain ⟨a,C,ha,hC,hcorr⟩ := additivePhaseCorrelationUniform hAS
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [hcorr] with X hX
  intro b k l hb hbR u hu huX θ φ hθφ
  rw [twoFrequencySourceMeanEqCorrelation,norm_mul,norm_mul,norm_ePhase,norm_ePhase,
    one_mul,one_mul]
  have hone : (1 : ℝ)≤Real.exp (a*Real.sqrt (lambda X)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hz : |((0 : ℤ) : ℝ)|≤Real.exp (a*Real.sqrt (lambda X)) := by
    simpa using (Real.exp_pos (a*Real.sqrt (lambda X))).le
  have hb' : |((b : ℤ) : ℝ)|≤Real.exp (a*Real.sqrt (lambda X)) := by
    simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ)≤b)] using hbR
  rcases hθφ with hθ | hφ
  · exact hX LambertDigits.Arithmetic.Model.omega omega_class (omegaTest φ)
      (omegaTest_oneBoundedMultiplicative φ) θ hθ 1 0 0 b le_rfl
      (by simpa using hone) (by exact_mod_cast (Ne.symm hb.ne')) hz hb' u hu huX
  · rw [twoFrequencyCorrelationSwap]
    exact hX LambertDigits.Arithmetic.Model.omega omega_class (omegaTest θ)
      (omegaTest_oneBoundedMultiplicative θ) φ hφ 1 0 b 0 le_rfl
      (by simpa using hone) (by exact_mod_cast hb.ne') hb' hz u hu huX

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the first
high-frequency rectangle costs only the AS bound for this exponent pair. -/
theorem twoFrequencyHighFirstBound {X u B : ℝ} (hLambda : 0<lambda X) (hB : 0≤B)
    (b k l : ℕ)
    (hcorr : ∀θ φ : ℝ, distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) θ →
      ‖twoFrequencySourceMean b k l u θ φ‖≤B) :
    ‖twoFrequencyHighFirst b k l X u‖≤B := by
  unfold twoFrequencyHighFirst
  have ho := norm_integral_le_of_norm_le_const (μ := frequencyMass)
    (f := fun θ => ∫φ,(highWeight X θ : ℂ)*twoFrequencySourceMean b k l u θ φ ∂frequencyMass)
    (C := B)
  rw [frequency_mass_real_univ,mul_one] at ho
  apply ho
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
    (s := Set.Icc (-1/2 : ℝ) (1/2))] with θ hθ
  by_cases hz : highWeight X θ=0
  · simpa only [hz,Complex.ofReal_zero,zero_mul,integral_zero,norm_zero] using hB
  · have hd := high_weight_support hLambda (abs_le.mpr ⟨by linarith [hθ.1],hθ.2⟩) hz
    have hi := norm_integral_le_of_norm_le_const (μ := frequencyMass)
      (f := fun φ => (highWeight X θ : ℂ)*twoFrequencySourceMean b k l u θ φ) (C := B)
    rw [frequency_mass_real_univ,mul_one] at hi
    apply hi
    filter_upwards [] with φ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (high_weight_nonneg X θ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (high_weight_le_one X θ)).trans (hcorr θ φ hd)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the remaining
high rectangle is bounded using the second factor as AS's first function. -/
theorem twoFrequencyHighSecondBound {X u B : ℝ} (hLambda : 0<lambda X) (hB : 0≤B)
    (b k l : ℕ)
    (hcorr : ∀θ φ : ℝ, distanceOfIntegers ((lambda X)^(-1/4 : ℝ)) φ →
      ‖twoFrequencySourceMean b k l u θ φ‖≤B) :
    ‖twoFrequencyHighSecond b k l X u‖≤B := by
  unfold twoFrequencyHighSecond
  have ho := norm_integral_le_of_norm_le_const (μ := frequencyMass)
    (f := fun θ => ∫φ,(eta (L₀ X*θ) : ℂ)*(highWeight X φ : ℂ)*
      twoFrequencySourceMean b k l u θ φ ∂frequencyMass) (C := B)
  rw [frequency_mass_real_univ,mul_one] at ho
  apply ho
  filter_upwards [] with θ
  have hi := norm_integral_le_of_norm_le_const (μ := frequencyMass)
    (f := fun φ => (eta (L₀ X*θ) : ℂ)*(highWeight X φ : ℂ)*
      twoFrequencySourceMean b k l u θ φ) (C := B)
  rw [frequency_mass_real_univ,mul_one] at hi
  apply hi
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))
    (s := Set.Icc (-1/2 : ℝ) (1/2))] with φ hφ
  by_cases hz : highWeight X φ=0
  · simpa only [hz,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero] using hB
  · have hd := high_weight_support hLambda (abs_le.mpr ⟨by linarith [hφ.1],hφ.2⟩) hz
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (eta_nonneg _),
      abs_of_nonneg (high_weight_nonneg X φ)]
    have hweight : eta (L₀ X*θ)*highWeight X φ≤1 :=
      (mul_le_of_le_one_left (high_weight_nonneg X φ) (eta_le_one _)).trans
        (high_weight_le_one X φ)
    exact (mul_le_of_le_one_left (norm_nonneg _) hweight).trans (hcorr θ φ hd)

end LambertDigits.Additive
