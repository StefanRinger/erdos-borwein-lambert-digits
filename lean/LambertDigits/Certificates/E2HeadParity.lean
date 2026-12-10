import LambertDigits.Certificates.Q2MassComparison
import LambertDigits.Certificates.Q2Calculation
import LambertDigits.Certificates.BasicData

/-!
# Exact leading-column parity for finite prefixes of the marked law

The internal carry comes from exactly `J` columns. The additional
leading column remains untruncated and is evaluated using its
established Poisson parity. Every event uses the same half-open
cylinder convention as the actual model laws.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace LambertDigits.Certificates

noncomputable section

/-- The probability of an even carry after `J` actual columns. -/
def prefixCarryEvenProbability (ρ : Measure ℕ) (J : ℕ) : ℝ :=
  (finiteColumnLaw ρ J).real {a : Fin J → ℕ | carryNat J a % 2 = 0}

def prefixCarryEvenIndicator (J : ℕ) (a : Fin J → ℕ) : ℝ :=
  if carryNat J a % 2 = 0 then 1 else 0

@[fun_prop] theorem measurable_prefixCarryEvenIndicator (J : ℕ) :
    Measurable (prefixCarryEvenIndicator J) := measurable_of_countable _

theorem integrable_prefixCarryEvenIndicator (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (J : ℕ) :
    Integrable (prefixCarryEvenIndicator J) (finiteColumnLaw ρ J) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_prefixCarryEvenIndicator J).aestronglyMeasurable
  exact Eventually.of_forall fun a => by
    unfold prefixCarryEvenIndicator
    split_ifs <;> norm_num

theorem prefixCarryEvenProbability_eq_integral (ρ : Measure ℕ) (J : ℕ) :
    prefixCarryEvenProbability ρ J =
      ∫ a, prefixCarryEvenIndicator J a ∂finiteColumnLaw ρ J := by
  have hs : MeasurableSet {a : Fin J → ℕ | carryNat J a % 2 = 0} :=
    MeasurableSet.of_discrete
  simpa only [prefixCarryEvenProbability, prefixCarryEvenIndicator,
    Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      (integral_indicator_one (μ := finiteColumnLaw ρ J) hs).symm

/-- The finite carry is exactly the floor of the actual prefix. -/
theorem prefixCarryEvenProbability_eq_prefix_floor (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (J : ℕ) :
    prefixCarryEvenProbability ρ J = (LambertDigits.Digits.Laws.columnProduct ρ).real
      {ω | ⌊LambertDigits.Certificates.Constants.binaryPrefix J ω⌋₊ % 2 = 0} := by
  have hs : MeasurableSet {a : Fin J → ℕ | carryNat J a % 2 = 0} :=
    MeasurableSet.of_discrete
  rw [prefixCarryEvenProbability, ← columnProduct_map_finiteColumns ρ J,
    map_measureReal_apply (by fun_prop) hs]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, carryNat_eq_floor_prefix,
    finiteBinaryPrefix_projection]

/-- Standard finite-product splitting, applied to the actual prefix law. -/
theorem finiteColumnLaw_head_tail (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (J : ℕ) :
    MeasurePreserving (fun a : Fin (J + 1) → ℕ => (a 0, Fin.tail a))
      (finiteColumnLaw ρ (J + 1)) (ρ.prod (finiteColumnLaw ρ J)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (J + 1) => ρ) 0
  change MeasurePreserving
    (fun a : Fin (J + 1) → ℕ => (a 0, Fin.removeNth 0 a))
      (finiteColumnLaw ρ (J + 1)) (ρ.prod (finiteColumnLaw ρ J)) at h
  simpa only [Fin.removeNth_zero] using h

theorem binaryPrefixZeroProbability_eq_head_integral (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (J : ℕ) :
    LambertDigits.Certificates.Constants.binaryPrefixZeroProbability ρ (J + 1) =
      ∫ a, ∫ n : ℕ, (if (n + carryNat J a) % 2 = 0 then 1 else 0 : ℝ)
        ∂ρ ∂finiteColumnLaw ρ J := by
  classical
  let f : ℕ × (Fin J → ℕ) → ℝ :=
    fun z => if (z.1 + carryNat J z.2) % 2 = 0 then 1 else 0
  have hfm : Measurable f := measurable_of_countable _
  have hf : Integrable f (ρ.prod (finiteColumnLaw ρ J)) := by
    apply (integrable_const (1 : ℝ)).mono' hfm.aestronglyMeasurable
    exact Eventually.of_forall fun z => by dsimp [f]; split_ifs <;> norm_num
  have hs : MeasurableSet {a : Fin (J + 1) → ℕ |
      Int.fract (finiteBinaryPrefix (J + 1) a) ∈ Set.Ico (0 : ℝ) (1 / 2)} :=
    MeasurableSet.of_discrete
  rw [binaryPrefixZeroProbability_eq_finite,
    ← integral_indicator_one (μ := finiteColumnLaw ρ (J + 1)) hs]
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply,
    finiteBinaryPrefix_zero_iff]
  change (∫ a, f (a 0, Fin.tail a) ∂finiteColumnLaw ρ (J + 1)) = _
  calc
    _ = ∫ z, f z ∂ρ.prod (finiteColumnLaw ρ J) := by
      simpa only [Function.comp_apply] using
        (finiteColumnLaw_head_tail ρ J).hasLaw.integral_comp hfm.aestronglyMeasurable
    _ = _ := integral_prod_symm f hf

/-- Exact, untruncated head parity for every odd-jump compound Poisson law. -/
theorem compoundPoisson_prefix_head_parity (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hodd : ∀ᵐ u ∂ν, Odd u) (J : ℕ) :
    LambertDigits.Certificates.Constants.binaryPrefixZeroProbability (LambertDigits.Digits.Laws.compoundPoissonLaw ν) (J + 1) =
      1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability (LambertDigits.Digits.Laws.compoundPoissonLaw ν) J - 1 / 2) := by
  classical
  rw [binaryPrefixZeroProbability_eq_head_integral]
  simp_rw [LambertDigits.Digits.Laws.compoundPoissonLaw_parity ν hodd,
    LambertDigits.Digits.Laws.integral_poissonOne_parity _ 0 (by decide)]
  have hp (a : Fin J → ℕ) :
      (if carryNat J a % 2 = 0 then (1 + Real.exp (-2)) / 2
        else (1 - Real.exp (-2)) / 2) =
      (1 - Real.exp (-2)) / 2 + Real.exp (-2) * prefixCarryEvenIndicator J a := by
    unfold prefixCarryEvenIndicator
    split_ifs <;> ring
  simp_rw [hp]
  rw [integral_add (integrable_const _)
      ((integrable_prefixCarryEvenIndicator (LambertDigits.Digits.Laws.compoundPoissonLaw ν) J).const_mul _),
    integral_const_mul, ← prefixCarryEvenProbability_eq_integral]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem tau_prefix_head_parity (π : LambertDigits.Digits.Laws.MarkDensity)
    (hπ : LambertDigits.Digits.Laws.marksDensities π) (J : ℕ) :
    LambertDigits.Certificates.Constants.binaryPrefixZeroProbability (LambertDigits.Digits.Laws.tauColumnLaw π hπ) (J + 1) =
      1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability (LambertDigits.Digits.Laws.tauColumnLaw π hπ) J - 1 / 2) := by
  exact compoundPoisson_prefix_head_parity (LambertDigits.Digits.Laws.integerMarkLaw π hπ)
    (LambertDigits.Digits.Laws.integerMarkLaw_odd_ae π hπ) J

theorem erdosBorwein_prefix_head_parity (J : ℕ) :
    LambertDigits.Certificates.Constants.binaryPrefixZeroProbability
        (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec) (J + 1) =
      1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability
          (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
            LambertDigits.Digits.Laws.elementaryMarkDensity_spec) J - 1 / 2) :=
  tau_prefix_head_parity LambertDigits.Digits.Laws.elementaryMarkDensity
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec J

theorem erdosBorwein_zero_probability_prefix_57_error_lt :
    |pZeroErdosBorwein - LambertDigits.Certificates.Constants.binaryPrefixZeroProbability
        (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 57| < 1 / (10 : ℝ) ^ 5 := by
  have h := LambertDigits.Certificates.Constants.erdosBorwein_zero_probability_prefix_error 57 24 (by decide)
  have hq := LambertDigits.Certificates.Constants.binaryParityUpper_pow_le_four_sevenths 24
  have hr : 4 * (2 : ℝ) ^ 24 / (2 : ℝ) ^ 57 + 2 * (4 / 7 : ℝ) ^ 24 <
      1 / (10 : ℝ) ^ 5 := by norm_num
  change |pZeroErdosBorwein - _| ≤ _ at h
  linarith

/-- 56 inner carry steps, one exact head step, and a proved model remainder. -/
theorem erdosBorwein_zero_probability_carry_56_error_lt :
    |pZeroErdosBorwein - (1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability
          (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
            LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 - 1 / 2))| <
      1 / (10 : ℝ) ^ 5 := by
  rw [← erdosBorwein_prefix_head_parity 56]
  exact erdosBorwein_zero_probability_prefix_57_error_lt

theorem one_eighth_lt_exp_neg_two : (1 / 8 : ℝ) < Real.exp (-2) := by
  have hL : (0 : ℝ) ≤ (expNegOneLower : ℝ) := by
    exact_mod_cast expNegOneLower_pos.le
  have hnum : (1 / 8 : ℝ) < (expNegOneLower : ℝ) ^ 2 := by
    norm_num [expNegOneLower]
  have hp := pow_le_pow_left₀ hL expNegOneLower_le 2
  have heq : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [heq] at hp
  exact hnum.trans_le hp

theorem exp_neg_two_lt_one_seventh : Real.exp (-2) < (1 / 7 : ℝ) := by
  have hnum : (expNegOneUpper : ℝ) ^ 2 < (1 / 7 : ℝ) := by
    norm_num [expNegOneUpper]
  have hp := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_le_upper 2
  have heq : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [heq] at hp
  exact hp.trans_lt hnum

/-- Conditional assembly only: the actual carry lower bound must be supplied
by the separate finite-certificate and mark-comparison proofs. -/
theorem erdosBorwein_lower_of_carryEven_56
    (hcarry : (51 / 100 : ℝ) ≤ prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56) :
    (501 / 1000 : ℝ) ≤ pZeroErdosBorwein := by
  have hrest := (abs_lt.mp erdosBorwein_zero_probability_carry_56_error_lt).1
  have hc : (1 / 100 : ℝ) ≤ prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 - 1 / 2 := by linarith
  have hmul : (1 / 800 : ℝ) ≤ Real.exp (-2) *
      (prefixCarryEvenProbability
        (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 - 1 / 2) := by
    calc
      (1 / 800 : ℝ) = (1 / 8) * (1 / 100) := by norm_num
      _ ≤ _ := mul_le_mul one_eighth_lt_exp_neg_two.le hc (by norm_num)
        (Real.exp_pos (-2)).le
  linarith only [hrest, hmul]

/-- The complementary retained odd mass supplies the needed actual carry upper bound. -/
theorem erdosBorwein_upper_of_carryEven_56
    (hcarry : prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 ≤ (63 / 100 : ℝ)) :
    pZeroErdosBorwein ≤ (52 / 100 : ℝ) := by
  have hrest := (abs_lt.mp erdosBorwein_zero_probability_carry_56_error_lt).2
  have hc : prefixCarryEvenProbability
      (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
        LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 - 1 / 2 ≤ (13 / 100 : ℝ) := by linarith
  have hmul : Real.exp (-2) *
      (prefixCarryEvenProbability
        (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec) 56 - 1 / 2) ≤ (13 / 700 : ℝ) := by
    calc
      _ ≤ Real.exp (-2) * (13 / 100) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos (-2)).le
      _ ≤ (1 / 7) * (13 / 100) :=
        mul_le_mul_of_nonneg_right exp_neg_two_lt_one_seventh.le (by norm_num)
      _ = _ := by norm_num
  linarith only [hrest, hmul]

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.prefixCarryEvenProbability_eq_prefix_floor
#print axioms LambertDigits.Certificates.prefixCarryEvenProbability_eq_prefix_floor
#check @LambertDigits.Certificates.compoundPoisson_prefix_head_parity
#print axioms LambertDigits.Certificates.compoundPoisson_prefix_head_parity
#check @LambertDigits.Certificates.erdosBorwein_prefix_head_parity
#print axioms LambertDigits.Certificates.erdosBorwein_prefix_head_parity
#check @LambertDigits.Certificates.erdosBorwein_zero_probability_prefix_57_error_lt
#print axioms LambertDigits.Certificates.erdosBorwein_zero_probability_prefix_57_error_lt
#check @LambertDigits.Certificates.erdosBorwein_zero_probability_carry_56_error_lt
#print axioms LambertDigits.Certificates.erdosBorwein_zero_probability_carry_56_error_lt
#check @LambertDigits.Certificates.one_eighth_lt_exp_neg_two
#print axioms LambertDigits.Certificates.one_eighth_lt_exp_neg_two
#check @LambertDigits.Certificates.erdosBorwein_lower_of_carryEven_56
#print axioms LambertDigits.Certificates.erdosBorwein_lower_of_carryEven_56
#check @LambertDigits.Certificates.erdosBorwein_upper_of_carryEven_56
#print axioms LambertDigits.Certificates.erdosBorwein_upper_of_carryEven_56
