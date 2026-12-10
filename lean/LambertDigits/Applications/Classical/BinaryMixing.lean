import LambertDigits.Applications.Classical.BinaryProduct

/-!
# The quantitative mixing limit of the binary distance test

The proof couples the full series with its finite prefix twice. Each
error is bounded by the expected positive remainder.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Applications.Classical

private theorem abs_integral_sub_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g r : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hr : Integrable r μ) (h : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ r ω) :
    |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ| ≤ ∫ ω, r ω ∂μ := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le (f := fun ω => f ω - g ω) hr
      (by simpa only [Real.norm_eq_abs] using h))

/-- Independence is evaluated for the actual two-variable test needed here. -/
theorem integral_binaryShift_prefix_eq_prod (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (s : ℕ) :
    (∫ ω, LambertDigits.Averages.circDist
        (LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω)) (LambertDigits.Certificates.Constants.binaryPrefix s ω)
      ∂LambertDigits.Digits.Laws.columnProduct ρ) =
    ∫ ω : LambertDigits.Digits.Laws.BinarySample × LambertDigits.Digits.Laws.BinarySample,
      LambertDigits.Averages.circDist (LambertDigits.Digits.Laws.binaryRandomSeries ω.1)
        (LambertDigits.Certificates.Constants.binaryPrefix s ω.2)
      ∂(LambertDigits.Digits.Laws.columnProduct ρ).prod (LambertDigits.Digits.Laws.columnProduct ρ) := by
  have hshift : Measurable (fun ω => LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω)) :=
    LambertDigits.Digits.Laws.measurable_binaryRandomSeries.comp (measurable_binaryShift s)
  have hpref := LambertDigits.Certificates.Constants.measurable_binaryPrefix s
  have hpair := (binaryShift_series_prefix_independent ρ s).map_prod_eq_prod_map_map
    hshift.aemeasurable hpref.aemeasurable
  rw [binaryShift_series_law] at hpair
  calc
    _ = ∫ p : ℝ × ℝ, LambertDigits.Averages.circDist p.1 p.2
        ∂(LambertDigits.Digits.Laws.columnProduct ρ).map
          (fun ω => (LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω),
            LambertDigits.Certificates.Constants.binaryPrefix s ω)) :=
      (integral_map_of_stronglyMeasurable (hshift.prodMk hpref)
        measurable_circDist_pair.stronglyMeasurable).symm
    _ = ∫ p : ℝ × ℝ, LambertDigits.Averages.circDist p.1 p.2
        ∂(LambertDigits.Digits.Laws.binaryRawLaw ρ).prod
          ((LambertDigits.Digits.Laws.columnProduct ρ).map (LambertDigits.Certificates.Constants.binaryPrefix s)) := by rw [hpair]
    _ = _ := by
      rw [LambertDigits.Digits.Laws.binaryRawLaw, Measure.map_prod_map _ _
        LambertDigits.Digits.Laws.measurable_binaryRandomSeries hpref,
        integral_map_of_stronglyMeasurable
          (LambertDigits.Digits.Laws.measurable_binaryRandomSeries.prodMap hpref)
          measurable_circDist_pair.stronglyMeasurable]
      rfl

/-- The circle test can be evaluated on the original product model. -/
theorem realShiftIntegral_binaryCircleLaw (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (s : ℕ) :
    realShiftIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ) s =
      ∫ ω, LambertDigits.Averages.circDist
        (LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω)) (LambertDigits.Digits.Laws.binaryRandomSeries ω)
        ∂LambertDigits.Digits.Laws.columnProduct ρ := by
  have hm : Measurable (fun x : ℝ => LambertDigits.Averages.circDist ((2 : ℝ)^s * x) x) :=
    measurable_circDist_pair.comp
      ((measurable_const.mul measurable_id).prodMk measurable_id)
  have hfrac : Measurable (fun ω : LambertDigits.Digits.Laws.BinarySample =>
      Int.fract (LambertDigits.Digits.Laws.binaryRandomSeries ω)) := by fun_prop
  rw [realShiftIntegral, LambertDigits.Digits.Laws.binaryCircleLaw,
    integral_map_of_stronglyMeasurable hfrac hm.stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [LambertDigits.Digits.Laws.summable_binaryTerm_ae ρ hρ] with ω hω
  have hfract := circDist_nat_mul_fract (2^s)
    (LambertDigits.Digits.Laws.binaryRandomSeries ω) (LambertDigits.Digits.Laws.binaryRandomSeries ω)
  push_cast at hfract
  rw [hfract, ← dist_coe_eq_circDist, binarySeries_scaled_circle s ω hω,
    dist_coe_eq_circDist]

/-- The product law of the limit is the law of two independent full series. -/
theorem realPairIntegral_binaryCircleLaw (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    realPairIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ) =
      ∫ ω : LambertDigits.Digits.Laws.BinarySample × LambertDigits.Digits.Laws.BinarySample,
        LambertDigits.Averages.circDist (LambertDigits.Digits.Laws.binaryRandomSeries ω.1)
          (LambertDigits.Digits.Laws.binaryRandomSeries ω.2)
        ∂(LambertDigits.Digits.Laws.columnProduct ρ).prod (LambertDigits.Digits.Laws.columnProduct ρ) := by
  have hi := integrable_circDist
    ((LambertDigits.Digits.Laws.binaryCircleLaw ρ).prod (LambertDigits.Digits.Laws.binaryCircleLaw ρ))
    measurable_fst measurable_snd
  have hfrac : Measurable (fun ω => Int.fract (LambertDigits.Digits.Laws.binaryRandomSeries ω)) := by fun_prop
  rw [realPairIntegral, ← integral_prod_symm _ hi,
    LambertDigits.Digits.Laws.binaryCircleLaw,
    Measure.map_prod_map _ _ hfrac hfrac,
    integral_map_of_stronglyMeasurable (hfrac.prodMap hfrac)
      measurable_circDist_pair.stronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω => circDist_fract _ _)

/-- First coupling error: replace the second coordinate by its prefix. -/
theorem integral_binaryShift_prefix_error (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (s : ℕ) :
    |(∫ ω, LambertDigits.Averages.circDist
          (LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω)) (LambertDigits.Digits.Laws.binaryRandomSeries ω)
        ∂LambertDigits.Digits.Laws.columnProduct ρ) -
      ∫ ω, LambertDigits.Averages.circDist
        (LambertDigits.Digits.Laws.binaryRandomSeries (binaryShift s ω)) (LambertDigits.Certificates.Constants.binaryPrefix s ω)
        ∂LambertDigits.Digits.Laws.columnProduct ρ| ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ)^s := by
  rw [← LambertDigits.Digits.Laws.integral_binaryRandomTail ρ hρ s]
  apply abs_integral_sub_le_integral
    (integrable_circDist _ (by fun_prop) (by fun_prop))
    (integrable_circDist _ (by fun_prop) (by fun_prop))
    (LambertDigits.Digits.Laws.integrable_binaryRandomTail ρ hρ s)
  filter_upwards [LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae ρ hρ s] with ω hω
  calc
    _ ≤ |LambertDigits.Digits.Laws.binaryRandomSeries ω - LambertDigits.Certificates.Constants.binaryPrefix s ω| :=
      circDist_diff_right_le _ _ _
    _ = LambertDigits.Digits.Laws.binaryRandomTail s ω := by
      rw [hω, add_sub_cancel_left, abs_of_nonneg (LambertDigits.Certificates.Constants.binaryRandomTail_nonneg s ω)]

/-- The second coupling error on the independent product space. -/
theorem integral_binaryPrefix_product_error (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (s : ℕ) :
    |(∫ ω : LambertDigits.Digits.Laws.BinarySample × LambertDigits.Digits.Laws.BinarySample,
        LambertDigits.Averages.circDist (LambertDigits.Digits.Laws.binaryRandomSeries ω.1)
          (LambertDigits.Certificates.Constants.binaryPrefix s ω.2)
        ∂(LambertDigits.Digits.Laws.columnProduct ρ).prod (LambertDigits.Digits.Laws.columnProduct ρ)) -
      ∫ ω : LambertDigits.Digits.Laws.BinarySample × LambertDigits.Digits.Laws.BinarySample,
        LambertDigits.Averages.circDist (LambertDigits.Digits.Laws.binaryRandomSeries ω.1)
          (LambertDigits.Digits.Laws.binaryRandomSeries ω.2)
        ∂(LambertDigits.Digits.Laws.columnProduct ρ).prod (LambertDigits.Digits.Laws.columnProduct ρ)| ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ)^s := by
  have htail := (LambertDigits.Digits.Laws.integrable_binaryRandomTail ρ hρ s).comp_snd
    (LambertDigits.Digits.Laws.columnProduct ρ)
  have hmean : (∫ ω : LambertDigits.Digits.Laws.BinarySample × LambertDigits.Digits.Laws.BinarySample,
        LambertDigits.Digits.Laws.binaryRandomTail s ω.2
        ∂(LambertDigits.Digits.Laws.columnProduct ρ).prod (LambertDigits.Digits.Laws.columnProduct ρ)) =
      (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ)^s := by
    rw [integral_fun_snd]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact LambertDigits.Digits.Laws.integral_binaryRandomTail ρ hρ s
  rw [← hmean]
  apply abs_integral_sub_le_integral
    (integrable_circDist _ (by fun_prop) (by fun_prop))
    (integrable_circDist _ (by fun_prop) (by fun_prop)) htail
  have hprod := (measurePreserving_snd
    (μ := LambertDigits.Digits.Laws.columnProduct ρ) (ν := LambertDigits.Digits.Laws.columnProduct ρ)).quasiMeasurePreserving.ae
      (LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae ρ hρ s)
  filter_upwards [hprod] with ω hω
  calc
    _ ≤ |LambertDigits.Certificates.Constants.binaryPrefix s ω.2 - LambertDigits.Digits.Laws.binaryRandomSeries ω.2| :=
      circDist_diff_right_le _ _ _
    _ = LambertDigits.Digits.Laws.binaryRandomTail s ω.2 := by
      rw [abs_sub_comm, hω, add_sub_cancel_left,
        abs_of_nonneg (LambertDigits.Certificates.Constants.binaryRandomTail_nonneg s ω.2)]

/-- Quantitative mixing for precisely the distance test needed in Corollary.
-/
theorem binaryCircleLaw_shiftIntegral_error (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (s : ℕ) :
    |realShiftIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ) s -
      realPairIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ)| ≤
      2 * (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ)^s := by
  rw [realShiftIntegral_binaryCircleLaw ρ hρ s, realPairIntegral_binaryCircleLaw ρ]
  have h₁ := integral_binaryShift_prefix_error ρ hρ s
  rw [integral_binaryShift_prefix_eq_prod ρ s] at h₁
  have h₂ := integral_binaryPrefix_product_error ρ hρ s
  calc
    _ ≤ _ := abs_sub_le _
      (∫ ω : LambertDigits.Digits.Laws.BinarySample × LambertDigits.Digits.Laws.BinarySample,
        LambertDigits.Averages.circDist (LambertDigits.Digits.Laws.binaryRandomSeries ω.1)
          (LambertDigits.Certificates.Constants.binaryPrefix s ω.2)
        ∂(LambertDigits.Digits.Laws.columnProduct ρ).prod (LambertDigits.Digits.Laws.columnProduct ρ)) _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- The actual mixing limit, rather than an assumed one. -/
theorem binaryCircleLaw_shiftIntegral_tendsto (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) :
    Tendsto (realShiftIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ)) atTop
      (𝓝 (realPairIntegral (LambertDigits.Digits.Laws.binaryCircleLaw ρ))) := by
  have hgeo : Tendsto (fun s : ℕ => 2 * (∫ n : ℕ, (n : ℝ) ∂ρ) / (2 : ℝ)^s)
      atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (2 * (∫ n : ℕ, (n : ℝ) ∂ρ))
    simpa only [mul_zero, div_pow, one_pow, div_eq_mul_inv, one_mul, inv_pow] using h
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
    (fun _ => dist_nonneg) (fun s => by
      simpa only [Real.dist_eq] using binaryCircleLaw_shiftIntegral_error ρ hρ s)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.binaryCircleLaw_shiftIntegral_error
#print axioms LambertDigits.Applications.Classical.binaryCircleLaw_shiftIntegral_tendsto
