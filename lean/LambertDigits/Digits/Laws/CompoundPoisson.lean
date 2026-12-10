import LambertDigits.Digits.Laws.CircleModelBasis
import LambertDigits.Digits.Laws.IntegerMarksDensities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The compound-Poisson column with the actual integer-mark distribution

The jump law is constructed from the derived natural densities.  The Poisson
count and the independent sequence of jumps live on their actual product space.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def integerMarkLaw (π : MarkDensity) (hπ : marksDensities π) : Measure ℕ :=
  Measure.sum (fun u : ℕ => ENNReal.ofReal (integerMarkDensity π hπ u) • Measure.dirac u)

instance integerMarkLaw_probability (π : MarkDensity) (hπ : marksDensities π) :
    IsProbabilityMeasure (integerMarkLaw π hπ) := by
  have hs : HasSum (integerMarkDensity π hπ) 1 := by
    simpa only [integerMarkDensity_tsum_eq_one] using (summable_integerMarkDensity π hπ).hasSum
  exact hs.isProbabilityMeasure_sum_dirac (integerMarkDensity_nonneg π hπ)

theorem integerMarkLaw_odd_ae (π : MarkDensity) (hπ : marksDensities π) :
    ∀ᵐ u ∂integerMarkLaw π hπ, Odd u := by
  unfold integerMarkLaw
  rw [Measure.ae_sum_iff]
  intro u
  by_cases hu : Odd u
  · apply Measure.ae_smul_measure
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hu
  · rw [integerMarkDensity_eq_zero_of_not_odd π hπ hu]
    simp

theorem integerMarkLaw_integrable_natCast (π : MarkDensity) (hπ : marksDensities π) :
    Integrable (fun u : ℕ => (u : ℝ)) (integerMarkLaw π hπ) := by
  rw [integerMarkLaw, integrable_sum_dirac_iff (by simp)]
  simp_rw [ENNReal.toReal_ofReal (integerMarkDensity_nonneg π hπ _)]
  simpa only [Real.norm_natCast, mul_comm] using summable_integerMarkDensity_moment π hπ

theorem integerMarkLaw_integral_natCast (π : MarkDensity) (hπ : marksDensities π) :
    (∫ u : ℕ, (u : ℝ) ∂integerMarkLaw π hπ) =
      ∑' u : ℕ, (u : ℝ) * integerMarkDensity π hπ u := by
  rw [integerMarkLaw, integral_sum_dirac (by simp)]
  simp_rw [ENNReal.toReal_ofReal (integerMarkDensity_nonneg π hπ _), smul_eq_mul, mul_comm]

theorem integerMarkLaw_moment_le_four (π : MarkDensity) (hπ : marksDensities π) :
    (∫ u : ℕ, (u : ℝ) ∂integerMarkLaw π hπ) ≤ 4 := by
  rw [integerMarkLaw_integral_natCast]
  exact integerMarkDensity_moment_le_four π hπ

/-- A Poisson count followed by an independent sequence of jumps. -/
def compoundSampleMeasure (ν : Measure ℕ) : Measure (ℕ × BinarySample) :=
  poissonOne.prod (columnProduct ν)

def compoundPoissonValue (z : ℕ × BinarySample) : ℕ := ∑ i ∈ range z.1, z.2 i

@[fun_prop] theorem measurable_compoundPoissonValue : Measurable compoundPoissonValue := by
  apply measurable_from_prod_countable_right
  intro n
  unfold compoundPoissonValue
  change Measurable (fun ω : BinarySample => ∑ i ∈ range n, ω i)
  fun_prop

def compoundPoissonLaw (ν : Measure ℕ) : Measure ℕ :=
  (compoundSampleMeasure ν).map compoundPoissonValue

instance compoundSampleMeasure_probability (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (compoundSampleMeasure ν) := by unfold compoundSampleMeasure; infer_instance

instance compoundPoissonLaw_probability (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (compoundPoissonLaw ν) :=
  (Measure.isProbabilityMeasure_map_iff measurable_compoundPoissonValue.aemeasurable).mpr inferInstance

private theorem integrable_jump_coordinate (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) (i : ℕ) :
    Integrable (fun ω : BinarySample => (ω i : ℝ)) (columnProduct ν) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).integrable_comp_of_integrable hν

private theorem integral_jump_coordinate (ν : Measure ℕ) [IsProbabilityMeasure ν] (i : ℕ) :
    (∫ ω : BinarySample, (ω i : ℝ) ∂columnProduct ν) = ∫ u : ℕ, (u : ℝ) ∂ν :=
  (hasLaw_column ν i).integral_comp (by fun_prop)

theorem integrable_compound_given_count (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) (n : ℕ) :
    Integrable (fun ω : BinarySample => (compoundPoissonValue (n, ω) : ℝ)) (columnProduct ν) := by
  simpa only [compoundPoissonValue, Nat.cast_sum] using
    integrable_finsetSum (range n) (fun i _ => integrable_jump_coordinate ν hν i)

theorem integral_compound_given_count (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) (n : ℕ) :
    (∫ ω : BinarySample, (compoundPoissonValue (n, ω) : ℝ) ∂columnProduct ν) =
      (n : ℝ) * (∫ u : ℕ, (u : ℝ) ∂ν) := by
  simp only [compoundPoissonValue, Nat.cast_sum]
  rw [integral_finsetSum (range n) (fun i _ => integrable_jump_coordinate ν hν i)]
  simp_rw [integral_jump_coordinate]
  simp

theorem integrable_compound_sample (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) :
    Integrable (fun z => (compoundPoissonValue z : ℝ)) (compoundSampleMeasure ν) := by
  apply (integrable_prod_iff (by fun_prop)).mpr
  constructor
  · exact Eventually.of_forall (integrable_compound_given_count ν hν)
  · simp_rw [Real.norm_natCast, integral_compound_given_count ν hν]
    exact integrable_poissonOne_natCast.mul_const _

theorem compoundPoissonLaw_integrable_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) :
    Integrable (fun u : ℕ => (u : ℝ)) (compoundPoissonLaw ν) := by
  unfold compoundPoissonLaw
  rw [integrable_map_measure (by fun_prop) measurable_compoundPoissonValue.aemeasurable]
  exact integrable_compound_sample ν hν

/-- Rate one preserves the first moment of the jump distribution. -/
theorem compoundPoissonLaw_integral_natCast (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : Integrable (fun u : ℕ => (u : ℝ)) ν) :
    (∫ u : ℕ, (u : ℝ) ∂compoundPoissonLaw ν) = ∫ u : ℕ, (u : ℝ) ∂ν := by
  rw [compoundPoissonLaw, integral_map measurable_compoundPoissonValue.aemeasurable (by fun_prop)]
  unfold compoundSampleMeasure
  rw [integral_prod _ (integrable_compound_sample ν hν)]
  simp_rw [integral_compound_given_count ν hν]
  rw [integral_mul_const, integral_poissonOne_natCast, one_mul]

def tauColumnLaw (π : MarkDensity) (hπ : marksDensities π) : Measure ℕ :=
  compoundPoissonLaw (integerMarkLaw π hπ)

instance tauColumnLaw_probability (π : MarkDensity) (hπ : marksDensities π) :
    IsProbabilityMeasure (tauColumnLaw π hπ) := by unfold tauColumnLaw; infer_instance

theorem tauColumnLaw_integrable_natCast (π : MarkDensity) (hπ : marksDensities π) :
    Integrable (fun u : ℕ => (u : ℝ)) (tauColumnLaw π hπ) :=
  compoundPoissonLaw_integrable_natCast _ (integerMarkLaw_integrable_natCast π hπ)

theorem tauColumnLaw_moment_le_four (π : MarkDensity) (hπ : marksDensities π) :
    (∫ u : ℕ, (u : ℝ) ∂tauColumnLaw π hπ) ≤ 4 := by
  rw [tauColumnLaw, compoundPoissonLaw_integral_natCast _ (integerMarkLaw_integrable_natCast π hπ)]
  exact integerMarkLaw_moment_le_four π hπ

theorem columnProduct_odd_ae (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hodd : ∀ᵐ u ∂ν, Odd u) :
    ∀ᵐ ω ∂columnProduct ν, ∀ i : ℕ, Odd (ω i) := by
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).quasiMeasurePreserving.ae hodd

theorem compoundPoissonValue_mod_two (n : ℕ) (ω : BinarySample) (hω : ∀ i, Odd (ω i)) :
    compoundPoissonValue (n, ω) % 2 = n % 2 := by
  unfold compoundPoissonValue
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (hω n)]
    simpa only [Nat.succ_eq_add_one, Nat.one_mod] using (Nat.add_mod n 1 2).symm

/-- Odd jumps make the parity of the compound sum exactly the parity of its Poisson count. -/
theorem compoundPoissonLaw_parity (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hodd : ∀ᵐ u ∂ν, Odd u) (a b : ℕ) :
    (∫ u : ℕ, (if (u + a) % 2 = b then 1 else 0 : ℝ) ∂compoundPoissonLaw ν) =
      ∫ n : ℕ, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂poissonOne := by
  rw [compoundPoissonLaw,
    integral_map measurable_compoundPoissonValue.aemeasurable (by fun_prop)]
  have hω : ∀ᵐ z : ℕ × BinarySample ∂compoundSampleMeasure ν, ∀ i : ℕ, Odd (z.2 i) :=
    (measurePreserving_snd (μ := poissonOne) (ν := columnProduct ν)).quasiMeasurePreserving.ae
      (columnProduct_odd_ae ν hodd)
  have heq : (fun z : ℕ × BinarySample =>
      (if (compoundPoissonValue z + a) % 2 = b then 1 else 0 : ℝ)) =ᵐ[compoundSampleMeasure ν]
      (fun z : ℕ × BinarySample => (if (z.1 + a) % 2 = b then 1 else 0 : ℝ)) := by
    filter_upwards [hω] with z hz
    have hp : (compoundPoissonValue z + a) % 2 = (z.1 + a) % 2 := by
      calc
        _ = (compoundPoissonValue z % 2 + a % 2) % 2 := Nat.add_mod _ _ _
        _ = (z.1 % 2 + a % 2) % 2 := by rw [compoundPoissonValue_mod_two z.1 z.2 hz]
        _ = _ := (Nat.add_mod _ _ _).symm
    simp only [hp]
  rw [integral_congr_ae heq]
  exact (measurePreserving_fst (μ := poissonOne) (ν := columnProduct ν)).hasLaw.integral_comp
    (f := fun n : ℕ => (if (n + a) % 2 = b then 1 else 0 : ℝ))
    (by fun_prop)

theorem tauColumnLaw_parity_bounds (π : MarkDensity) (hπ : marksDensities π)
    (a b : ℕ) (hb : b < 2) :
    (1 - Real.exp (-2)) / 2 ≤
        (∫ n : ℕ, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂tauColumnLaw π hπ) ∧
      (∫ n : ℕ, (if (n + a) % 2 = b then 1 else 0 : ℝ) ∂tauColumnLaw π hπ) ≤
        (1 + Real.exp (-2)) / 2 := by
  simpa only [tauColumnLaw,
    compoundPoissonLaw_parity _ (integerMarkLaw_odd_ae π hπ)] using
      integral_poissonOne_parity_bounds a b hb

/-- The actual marked circle model, using the compound-Poisson column law. -/
def tauCircleLaw (π : MarkDensity) (hπ : marksDensities π) : Measure ℝ :=
  binaryCircleLaw (tauColumnLaw π hπ)

instance tauCircleLaw_probability (π : MarkDensity) (hπ : marksDensities π) :
    IsProbabilityMeasure (tauCircleLaw π hπ) := by unfold tauCircleLaw; infer_instance

theorem tauRawLaw_head_tail (π : MarkDensity) (hπ : marksDensities π) :
    binaryRawLaw (tauColumnLaw π hπ) =
      ((tauColumnLaw π hπ).prod (binaryRawLaw (tauColumnLaw π hπ))).map
        (fun p : ℕ × ℝ => ((p.1 : ℝ) + p.2) / 2) :=
  binaryRawLaw_head_tail _ (tauColumnLaw_integrable_natCast π hπ)

theorem integral_tauRandomTail_le (π : MarkDensity) (hπ : marksDensities π) (R : ℕ) :
    (∫ ω, binaryRandomTail R ω ∂columnProduct (tauColumnLaw π hπ)) ≤ 4 / (2 : ℝ) ^ R := by
  rw [integral_binaryRandomTail _ (tauColumnLaw_integrable_natCast π hπ)]
  exact div_le_div_of_nonneg_right (tauColumnLaw_moment_le_four π hπ) (by positivity)

end
end LambertDigits.Digits.Laws
