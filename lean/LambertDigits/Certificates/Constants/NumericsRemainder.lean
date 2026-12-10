import LambertDigits.Certificates.Constants.NumericsTail
import LambertDigits.Certificates.Constants.NumericsCarry
import LambertDigits.Digits.Laws.MarksDensitiesExistence

/-!
# Prefix error of the actual zero-cylinder probability

The finite prefix is evaluated under the same existing product measure
as the full series. The remainder consists of a Markov remainder and
two actual boundary cylinders of the full circle law. The model
specializations insert the previously established word-mass bounds.
-/

open MeasureTheory Filter
open scoped Topology symmDiff

namespace LambertDigits.Certificates.Constants

noncomputable section

open LambertDigits.Digits.Laws

/-- The zero-digit probability of the actual finite prefix. -/
def binaryPrefixZeroProbability (ρ : Measure ℕ) (J : ℕ) : ℝ :=
  (columnProduct ρ).real {ω | wordCode 2 1 (binaryPrefix J ω) = 0}

theorem binaryPrefixZeroProbability_eq_fract (ρ : Measure ℕ) (J : ℕ) :
    binaryPrefixZeroProbability ρ J = (columnProduct ρ).real
      {ω | Int.fract (binaryPrefix J ω) ∈ Set.Ico (0 : ℝ) (1 / 2)} := by
  unfold binaryPrefixZeroProbability
  congr 1
  ext ω
  simpa using
    (wordCode_eq_iff_fract_mem (by decide : 0 < (2 : ℕ)) 1 0 (binaryPrefix J ω))

theorem binaryCircleLaw_wordMass_eq_series_probability
    (ρ : Measure ℕ) (R v : ℕ) :
    binaryWordMass (binaryCircleLaw ρ) R v =
      (columnProduct ρ).real {ω | wordCode 2 R (binaryRandomSeries ω) = v} := by
  rw [binaryCircleLaw_wordMass, binaryWordMass_eq_measure, binaryRawLaw]
  have hs : MeasurableSet {x : ℝ | wordCode 2 R x = v} :=
    (measurableSet_singleton v).preimage (measurable_wordCode R)
  simpa only [Set.preimage_setOf_eq] using
    (map_measureReal_apply (μ := columnProduct ρ) measurable_binaryRandomSeries hs)

theorem binaryCircleLaw_zeroMass_eq (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    binaryWordMass (binaryCircleLaw ρ) 1 0 =
      (binaryCircleLaw ρ).real (Set.Ico (0 : ℝ) (1 / 2)) := by
  simpa using (binaryCircleLaw_wordMass_eq_Ico ρ 1 0)

/-- A general positive tail remainder with the two actual boundary masses.
The bound holds even without the extra condition `r ≤ J`
usually imposed in numerical applications. -/
theorem binary_zero_probability_prefix_error_two_cylinders
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ)
    (J r : ℕ) (hr : 1 ≤ r) :
    |(binaryCircleLaw ρ).real (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability ρ J| ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J +
        binaryWordMass (binaryCircleLaw ρ) r 0 +
        binaryWordMass (binaryCircleLaw ρ) r (2 ^ (r - 1)) := by
  let P := columnProduct ρ
  let A : Set BinarySample := {ω | wordCode 2 1 (binaryRandomSeries ω) = 0}
  let B : Set BinarySample := {ω | wordCode 2 1 (binaryPrefix J ω) = 0}
  let E : Set BinarySample := {ω | 1 / (2 : ℝ) ^ r ≤ binaryRandomTail J ω}
  let C : Set BinarySample := {ω | wordCode 2 r (binaryRandomSeries ω) = 0}
  let D : Set BinarySample :=
    {ω | wordCode 2 r (binaryRandomSeries ω) = 2 ^ (r - 1)}
  have hA : MeasurableSet A :=
    (measurableSet_singleton 0).preimage
      ((measurable_wordCode 1).comp measurable_binaryRandomSeries)
  have hB : MeasurableSet B :=
    (measurableSet_singleton 0).preimage
      ((measurable_wordCode 1).comp (measurable_binaryPrefix J))
  have hcover : (A ∆ B : Set BinarySample) ≤ᵐ[P]
      (E ∪ (C ∪ D) : Set BinarySample) := by
    filter_upwards [binaryRandomSeries_eq_prefix_add_tail_ae ρ hρ J] with ω hω
    intro hchange
    by_cases ht : 1 / (2 : ℝ) ^ r ≤ binaryRandomTail J ω
    · exact Or.inl ht
    · right
      have hdisagree : ¬ (wordCode 2 1 (binaryPrefix J ω) = 0 ↔
          wordCode 2 1 (binaryPrefix J ω + binaryRandomTail J ω) = 0) := by
        intro heq
        change
          (wordCode 2 1 (binaryRandomSeries ω) = 0 ∧
              ¬ wordCode 2 1 (binaryPrefix J ω) = 0) ∨
            (wordCode 2 1 (binaryPrefix J ω) = 0 ∧
              ¬ wordCode 2 1 (binaryRandomSeries ω) = 0) at hchange
        rw [hω] at hchange
        rcases hchange with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact hb (heq.mpr ha)
        · exact ha (heq.mp hb)
      have hc := binary_zero_change_small_tail r hr (binaryPrefix J ω)
        (binaryRandomTail J ω) (binaryRandomTail_nonneg J ω)
        (lt_of_not_ge ht) hdisagree
      change wordCode 2 r (binaryRandomSeries ω) = 0 ∨
        wordCode 2 r (binaryRandomSeries ω) = 2 ^ (r - 1)
      simpa only [← hω] using hc
  have hprob : P.real (A ∆ B) ≤ P.real E + P.real C + P.real D := by
    calc
      P.real (A ∆ B) ≤ P.real (E ∪ (C ∪ D)) :=
        ENNReal.toReal_mono (by finiteness) (measure_mono_ae hcover)
      _ ≤ P.real E + P.real (C ∪ D) := measureReal_union_le E (C ∪ D)
      _ ≤ P.real E + P.real C + P.real D := by
        have hu := measureReal_union_le (μ := P) C D
        linarith
  have htail : P.real E ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J :=
    binaryRandomTail_probability_le ρ hρ J r
  have hC : P.real C = binaryWordMass (binaryCircleLaw ρ) r 0 :=
    (binaryCircleLaw_wordMass_eq_series_probability ρ r 0).symm
  have hD : P.real D = binaryWordMass (binaryCircleLaw ρ) r (2 ^ (r - 1)) :=
    (binaryCircleLaw_wordMass_eq_series_probability ρ r (2 ^ (r - 1))).symm
  calc
    |(binaryCircleLaw ρ).real (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability ρ J| = |P.real A - P.real B| := by
      rw [← binaryCircleLaw_zeroMass_eq ρ,
        binaryCircleLaw_wordMass_eq_series_probability]
      rfl
    _ ≤ P.real (A ∆ B) :=
      abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hB.nullMeasurableSet
    _ ≤ P.real E + P.real C + P.real D := hprob
    _ ≤ (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J +
        binaryWordMass (binaryCircleLaw ρ) r 0 +
        binaryWordMass (binaryCircleLaw ρ) r (2 ^ (r - 1)) := by
      rw [hC, hD]
      linarith

/-- Geometric word-mass bounds give the two-cylinder remainder. -/
theorem binary_zero_probability_prefix_error
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ)
    (J r : ℕ) (hr : 1 ≤ r) (q : ℝ)
    (hword : ∀ v : ℕ, v < 2 ^ r →
      binaryWordMass (binaryCircleLaw ρ) r v ≤ q ^ r) :
    |(binaryCircleLaw ρ).real (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability ρ J| ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J + 2 * q ^ r := by
  have h0 := hword 0 (by positivity)
  have hv : 2 ^ (r - 1) < 2 ^ r := by
    have hp : 0 < (2 : ℕ) ^ (r - 1) := by positivity
    have heq : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
      calc
        (2 : ℕ) ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
        _ = 2 ^ (r - 1) * 2 := pow_succ _ _
    omega
  have hhalf := hword (2 ^ (r - 1)) hv
  have h := binary_zero_probability_prefix_error_two_cylinders ρ hρ J r hr
  linarith

/-- The actual Q₂ circle law, with an established word bound and moment 1. -/
theorem qTwo_zero_probability_prefix_error (J r : ℕ) (hr : 1 ≤ r) :
    |unmarkedCircleLaw.real (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability poissonOne J| ≤
      (2 : ℝ) ^ r / (2 : ℝ) ^ J + 2 * binaryParityUpper ^ r := by
  have h := binary_zero_probability_prefix_error poissonOne
    integrable_poissonOne_natCast J r hr binaryParityUpper
    (fun v hv => (unmarkedCircleLaw_word_bounds r v hv).2)
  simpa only [integral_poissonOne_natCast, one_mul, unmarkedCircleLaw] using h

/-- The actual marked circle law, with an established word bound
and the existing general moment bound 4. -/
theorem tau_zero_probability_prefix_error
    (π : MarkDensity) (hπ : marksDensities π) (J r : ℕ) (hr : 1 ≤ r) :
    |(tauCircleLaw π hπ).real (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability (tauColumnLaw π hπ) J| ≤
      4 * (2 : ℝ) ^ r / (2 : ℝ) ^ J + 2 * binaryParityUpper ^ r := by
  have h := binary_zero_probability_prefix_error (tauColumnLaw π hπ)
    (tauColumnLaw_integrable_natCast π hπ) J r hr binaryParityUpper
    (fun v hv => (tauCircleLaw_word_bounds π hπ r v hv).2)
  have hm : (∫ n : ℕ, (n : ℝ) ∂tauColumnLaw π hπ) *
      (2 : ℝ) ^ r / (2 : ℝ) ^ J ≤ 4 * (2 : ℝ) ^ r / (2 : ℝ) ^ J := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (tauColumnLaw_moment_le_four π hπ) (by positivity)
  change |(binaryCircleLaw (tauColumnLaw π hπ)).real (Set.Ico (0 : ℝ) (1 / 2)) -
    binaryPrefixZeroProbability (tauColumnLaw π hπ) J| ≤ _
  exact h.trans (by linarith)

/-- The concrete Erdős–Borwein circle law with the existing elementary marks. -/
theorem erdosBorwein_zero_probability_prefix_error (J r : ℕ) (hr : 1 ≤ r) :
    |(tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec).real
        (Set.Ico (0 : ℝ) (1 / 2)) -
        binaryPrefixZeroProbability
          (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) J| ≤
      4 * (2 : ℝ) ^ r / (2 : ℝ) ^ J + 2 * binaryParityUpper ^ r :=
  tau_zero_probability_prefix_error elementaryMarkDensity elementaryMarkDensity_spec J r hr

end
end LambertDigits.Certificates.Constants

#check @LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error_two_cylinders
#print axioms LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error_two_cylinders
#check @LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error
#print axioms LambertDigits.Certificates.Constants.binary_zero_probability_prefix_error
#check @LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_error
#print axioms LambertDigits.Certificates.Constants.qTwo_zero_probability_prefix_error
#check @LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_error
#print axioms LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_error
