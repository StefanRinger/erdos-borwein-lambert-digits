import LambertDigits.Certificates.E2CompoundComparison

/-!
# A boundary cylinder for the actual carry and exact leading-column parity

A small positive series remainder can change floor parity only when
the full value ends in the boundary cylinder at zero. The independent
leading column then multiplies the carry error by `exp (-2)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology symmDiff

namespace LambertDigits.Certificates

open LambertDigits.Digits.Laws

noncomputable section

def rawCarryEvenProbability (ρ : Measure ℕ) : ℝ :=
  (LambertDigits.Digits.Laws.binaryRawLaw ρ).real {x : ℝ | ⌊x⌋₊ % 2 = 0}

def rawCarryEvenIndicator (x : ℝ) : ℝ := if ⌊x⌋₊ % 2 = 0 then 1 else 0

@[fun_prop] theorem measurable_rawCarryEvenIndicator : Measurable rawCarryEvenIndicator := by
  unfold rawCarryEvenIndicator
  exact Measurable.ite ((measurableSet_singleton 0).preimage (by fun_prop))
    measurable_const measurable_const

theorem integrable_rawCarryEvenIndicator (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    Integrable rawCarryEvenIndicator (LambertDigits.Digits.Laws.binaryRawLaw ρ) := by
  apply integrable_unitTest _ _ measurable_rawCarryEvenIndicator
  intro x
  unfold rawCarryEvenIndicator
  split_ifs <;> norm_num

theorem rawCarryEvenProbability_eq_integral (ρ : Measure ℕ) :
    rawCarryEvenProbability ρ = ∫ x, rawCarryEvenIndicator x ∂LambertDigits.Digits.Laws.binaryRawLaw ρ := by
  have hs : MeasurableSet {x : ℝ | ⌊x⌋₊ % 2 = 0} :=
    (measurableSet_singleton 0).preimage (by fun_prop)
  simpa only [rawCarryEvenProbability, rawCarryEvenIndicator,
    Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
      (integral_indicator_one (μ := LambertDigits.Digits.Laws.binaryRawLaw ρ) hs).symm

theorem rawCarryEvenProbability_eq_series (ρ : Measure ℕ) :
    rawCarryEvenProbability ρ = (LambertDigits.Digits.Laws.columnProduct ρ).real
      {ω | ⌊LambertDigits.Digits.Laws.binaryRandomSeries ω⌋₊ % 2 = 0} := by
  have hs : MeasurableSet {x : ℝ | ⌊x⌋₊ % 2 = 0} :=
    (measurableSet_singleton 0).preimage (by fun_prop)
  rw [rawCarryEvenProbability, LambertDigits.Digits.Laws.binaryRawLaw,
    map_measureReal_apply LambertDigits.Digits.Laws.measurable_binaryRandomSeries hs]
  rfl

theorem compoundPoisson_circle_head_parity (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) (hodd : ∀ᵐ u ∂ν, Odd u) :
    (LambertDigits.Digits.Laws.binaryCircleLaw (LambertDigits.Digits.Laws.compoundPoissonLaw ν)).real
        (Set.Ico (0 : ℝ) (1 / 2)) =
      1 / 2 + Real.exp (-2) *
        (rawCarryEvenProbability (LambertDigits.Digits.Laws.compoundPoissonLaw ν) - 1 / 2) := by
  let ρ := LambertDigits.Digits.Laws.compoundPoissonLaw ν
  have hρ := LambertDigits.Digits.Laws.compoundPoissonLaw_integrable_natCast ν hν
  have hhead := LambertDigits.Digits.Laws.binaryWordMass_head_tail ρ (LambertDigits.Digits.Laws.binaryRawLaw ρ)
    (LambertDigits.Digits.Laws.binaryRawLaw_nonneg_ae ρ) (LambertDigits.Digits.Laws.binaryRawLaw_head_tail ρ hρ) 0 0
  simp only [Nat.zero_add, pow_zero, Nat.zero_mod, Nat.zero_div,
    LambertDigits.Digits.Laws.wordCode_zero, if_true] at hhead
  rw [← LambertDigits.Certificates.Constants.binaryCircleLaw_zeroMass_eq, LambertDigits.Digits.Laws.binaryCircleLaw_wordMass]
  change LambertDigits.Digits.Laws.binaryWordMass (LambertDigits.Digits.Laws.binaryRawLaw ρ) 1 0 = _
  rw [hhead]
  simp only [LambertDigits.Digits.Laws.parityMass, ρ]
  simp_rw [LambertDigits.Digits.Laws.compoundPoissonLaw_parity ν hodd,
    LambertDigits.Digits.Laws.integral_poissonOne_parity _ 0 (by decide)]
  have hp (x : ℝ) :
      (if ⌊x⌋₊ % 2 = 0 then (1 + Real.exp (-2)) / 2 else (1 - Real.exp (-2)) / 2) =
      (1 - Real.exp (-2)) / 2 + Real.exp (-2) * rawCarryEvenIndicator x := by
    unfold rawCarryEvenIndicator
    split_ifs <;> ring
  simp_rw [hp]
  rw [integral_add (integrable_const _)
      ((integrable_rawCarryEvenIndicator (LambertDigits.Digits.Laws.compoundPoissonLaw ν)).const_mul _),
    integral_const_mul, ← rawCarryEvenProbability_eq_integral]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem erdosBorwein_circle_head_parity :
    pZeroErdosBorwein = 1 / 2 + Real.exp (-2) *
      (rawCarryEvenProbability
        (LambertDigits.Digits.Laws.tauColumnLaw LambertDigits.Digits.Laws.elementaryMarkDensity
          LambertDigits.Digits.Laws.elementaryMarkDensity_spec) - 1 / 2) :=
  compoundPoisson_circle_head_parity
    (LambertDigits.Digits.Laws.integerMarkLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec)
    (LambertDigits.Digits.Laws.integerMarkLaw_integrable_natCast _ _)
    (LambertDigits.Digits.Laws.integerMarkLaw_odd_ae _ _)

/-- Crossing any integer with a positive increment leaves a fractional part below that increment. -/
theorem fract_lt_of_natFloor_change (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hne : ⌊x⌋₊ ≠ ⌊x + t⌋₊) : Int.fract (x + t) < t := by
  have hmono : ⌊x⌋₊ ≤ ⌊x + t⌋₊ := Nat.floor_mono (by linarith)
  have hlt : ⌊x⌋₊ < ⌊x + t⌋₊ := lt_of_le_of_ne hmono hne
  have hcast : (⌊x⌋₊ : ℝ) + 1 ≤ (⌊x + t⌋₊ : ℝ) := by exact_mod_cast hlt
  have hxlt : x < (⌊x + t⌋₊ : ℝ) := (Nat.lt_floor_add_one x).trans_le hcast
  rw [Int.fract, ← natCast_floor_eq_intCast_floor (by linarith : 0 ≤ x + t)]
  linarith

theorem carry_change_small_tail (r : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht0 : 0 ≤ t)
    (ht : t < 1 / (2 : ℝ) ^ r) (hne : ⌊x⌋₊ ≠ ⌊x + t⌋₊) :
    LambertDigits.Digits.Laws.wordCode 2 r (x + t) = 0 := by
  apply (LambertDigits.Digits.Laws.wordCode_eq_iff_fract_mem (by decide : 0 < (2 : ℕ)) r 0 (x + t)).mpr
  simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_ofNat]
  exact ⟨Int.fract_nonneg _, (fract_lt_of_natFloor_change x t hx ht0 hne).trans ht⟩

theorem rawCarryEven_prefix_error_one_cylinder (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun n : ℕ => (n : ℝ)) ρ) (J r : ℕ) :
    |rawCarryEvenProbability ρ - prefixCarryEvenProbability ρ J| ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J +
        binaryWordMass (binaryCircleLaw ρ) r 0 := by
  let P := columnProduct ρ
  let A : Set BinarySample := {ω | ⌊binaryRandomSeries ω⌋₊ % 2 = 0}
  let B : Set BinarySample := {ω | ⌊LambertDigits.Certificates.Constants.binaryPrefix J ω⌋₊ % 2 = 0}
  let E : Set BinarySample := {ω | 1 / (2 : ℝ) ^ r ≤ binaryRandomTail J ω}
  let C : Set BinarySample := {ω | wordCode 2 r (binaryRandomSeries ω) = 0}
  have hA : MeasurableSet A := (measurableSet_singleton 0).preimage (by fun_prop)
  have hB : MeasurableSet B := (measurableSet_singleton 0).preimage (by fun_prop)
  have hcover : (A ∆ B : Set BinarySample) ≤ᵐ[P] (E ∪ C : Set BinarySample) := by
    filter_upwards [LambertDigits.Certificates.Constants.binaryRandomSeries_eq_prefix_add_tail_ae ρ hρ J] with ω hω
    intro hchange
    by_cases ht : 1 / (2 : ℝ) ^ r ≤ binaryRandomTail J ω
    · exact Or.inl ht
    · right
      have hne : ⌊LambertDigits.Certificates.Constants.binaryPrefix J ω⌋₊ ≠
          ⌊LambertDigits.Certificates.Constants.binaryPrefix J ω + binaryRandomTail J ω⌋₊ := by
        intro hsame
        change (⌊binaryRandomSeries ω⌋₊ % 2 = 0 ∧
            ¬ ⌊LambertDigits.Certificates.Constants.binaryPrefix J ω⌋₊ % 2 = 0) ∨
          (⌊LambertDigits.Certificates.Constants.binaryPrefix J ω⌋₊ % 2 = 0 ∧
            ¬ ⌊binaryRandomSeries ω⌋₊ % 2 = 0) at hchange
        rw [hω, ← hsame] at hchange
        tauto
      have hc := carry_change_small_tail r (LambertDigits.Certificates.Constants.binaryPrefix J ω)
        (binaryRandomTail J ω) (LambertDigits.Certificates.Constants.binaryPrefix_nonneg J ω)
        (LambertDigits.Certificates.Constants.binaryRandomTail_nonneg J ω) (lt_of_not_ge ht) hne
      change wordCode 2 r (binaryRandomSeries ω) = 0
      simpa only [← hω] using hc
  have hprob : P.real (A ∆ B) ≤ P.real E + P.real C := by
    calc
      _ ≤ P.real (E ∪ C) :=
        ENNReal.toReal_mono (by finiteness) (measure_mono_ae hcover)
      _ ≤ _ := measureReal_union_le E C
  have htail : P.real E ≤
      (∫ n : ℕ, (n : ℝ) ∂ρ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J :=
    LambertDigits.Certificates.Constants.binaryRandomTail_probability_le ρ hρ J r
  have hC : P.real C = binaryWordMass (binaryCircleLaw ρ) r 0 :=
    (LambertDigits.Certificates.Constants.binaryCircleLaw_wordMass_eq_series_probability ρ r 0).symm
  calc
    _ = |P.real A - P.real B| := by
      rw [rawCarryEvenProbability_eq_series, prefixCarryEvenProbability_eq_prefix_floor]
    _ ≤ P.real (A ∆ B) :=
      abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hB.nullMeasurableSet
    _ ≤ P.real E + P.real C := hprob
    _ ≤ _ := by rw [hC]; exact add_le_add htail le_rfl

theorem tau_carry_even_prefix_error (π : MarkDensity) (hπ : marksDensities π) (J r : ℕ) :
    |rawCarryEvenProbability (tauColumnLaw π hπ) -
        prefixCarryEvenProbability (tauColumnLaw π hπ) J| ≤
      4 * (2 : ℝ) ^ r / (2 : ℝ) ^ J + binaryParityUpper ^ r := by
  have h := rawCarryEven_prefix_error_one_cylinder (tauColumnLaw π hπ)
    (tauColumnLaw_integrable_natCast π hπ) J r
  have hw := (tauCircleLaw_word_bounds π hπ r 0 (by positivity)).2
  have hm : (∫ n : ℕ, (n : ℝ) ∂tauColumnLaw π hπ) * (2 : ℝ) ^ r / (2 : ℝ) ^ J ≤
      4 * (2 : ℝ) ^ r / (2 : ℝ) ^ J := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (tauColumnLaw_moment_le_four π hπ) (by positivity)
  exact h.trans (add_le_add hm hw)

theorem erdosBorwein_zero_probability_carry_error (J r : ℕ) :
    |pZeroErdosBorwein - (1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability
          (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) J - 1 / 2))| ≤
      Real.exp (-2) * (4 * (2 : ℝ) ^ r / (2 : ℝ) ^ J + binaryParityUpper ^ r) := by
  have heq : pZeroErdosBorwein - (1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability
          (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) J - 1 / 2)) =
      Real.exp (-2) *
        (rawCarryEvenProbability (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) -
          prefixCarryEvenProbability (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) J) := by
    rw [erdosBorwein_circle_head_parity]
    ring
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos (-2))]
  exact mul_le_mul_of_nonneg_left
    (tau_carry_even_prefix_error elementaryMarkDensity elementaryMarkDensity_spec J r)
    (Real.exp_pos (-2)).le

/-- A genuine carry correction substantially smaller than the original coarse prefix bound. -/
theorem erdosBorwein_zero_probability_carry_56_error_sharp :
    |pZeroErdosBorwein - (1 / 2 + Real.exp (-2) *
        (prefixCarryEvenProbability
          (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) 56 - 1 / 2))| <
      16 / (10 : ℝ) ^ 9 := by
  have h := erdosBorwein_zero_probability_carry_error 56 30
  have hq := LambertDigits.Certificates.Constants.binaryParityUpper_pow_le_four_sevenths 30
  have hq0 := binaryParityUpper_pos.le
  have hm : Real.exp (-2) *
      (4 * (2 : ℝ) ^ 30 / (2 : ℝ) ^ 56 + binaryParityUpper ^ 30) ≤
      (1 / 7) * (4 * (2 : ℝ) ^ 30 / (2 : ℝ) ^ 56 + (4 / 7 : ℝ) ^ 30) := by
    exact mul_le_mul exp_neg_two_lt_one_seventh.le (by linarith) (by positivity) (by norm_num)
  have hn : (1 / 7 : ℝ) *
      (4 * (2 : ℝ) ^ 30 / (2 : ℝ) ^ 56 + (4 / 7 : ℝ) ^ 30) < 16 / (10 : ℝ) ^ 9 := by
    norm_num
  exact (h.trans hm).trans_lt hn

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.compoundPoisson_circle_head_parity
#print axioms LambertDigits.Certificates.compoundPoisson_circle_head_parity
#check @LambertDigits.Certificates.carry_change_small_tail
#print axioms LambertDigits.Certificates.carry_change_small_tail
#check @LambertDigits.Certificates.rawCarryEven_prefix_error_one_cylinder
#print axioms LambertDigits.Certificates.rawCarryEven_prefix_error_one_cylinder
#check @LambertDigits.Certificates.erdosBorwein_zero_probability_carry_56_error_sharp
#print axioms LambertDigits.Certificates.erdosBorwein_zero_probability_carry_56_error_sharp
