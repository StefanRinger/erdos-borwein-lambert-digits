import LambertDigits.Certificates.E2MarkComparison
import LambertDigits.Certificates.E2CompoundComparison

/-! Event errors give the error for bounded tests without a factor of two. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
open LambertDigits.Digits.Laws

namespace LambertDigits.Certificates

noncomputable section

attribute [local instance] Classical.propDecidable

theorem integrable_unit_test_nat (μ : Measure ℕ) [IsFiniteMeasure μ]
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) : Integrable f μ := by
  exact integrable_unitTest μ f (by fun_prop) hf

theorem summable_atom_unit_test (μ : Measure ℕ) [IsFiniteMeasure μ]
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    Summable (fun n => μ.real {n} * f n) := by
  have h := integrable_unit_test_nat μ f hf
  rw [← Measure.sum_smul_dirac μ] at h
  simpa only [measureReal_def, Real.norm_eq_abs, abs_of_nonneg (hf _).1] using h.summable_of_dirac

theorem unit_test_upper_of_event_error (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : ∀ P : ℕ → Prop, |μ.real {n | P n} - ν.real {n | P n}| ≤ ε)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    (∫ n, f n ∂μ) - (∫ n, f n ∂ν) ≤ ε := by
  let P : ℕ → Prop := fun n => ν.real {n} ≤ μ.real {n}
  let g : ℕ → ℝ := fun n => if P n then 1 else 0
  have hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1 := by intro n; dsimp [g]; split_ifs <;> norm_num
  have hμf := summable_atom_unit_test μ f hf
  have hνf := summable_atom_unit_test ν f hf
  have hμg := summable_atom_unit_test μ g hg
  have hνg := summable_atom_unit_test ν g hg
  have hpoint : ∀ n, μ.real {n} * f n - ν.real {n} * f n ≤
      μ.real {n} * g n - ν.real {n} * g n := by
    intro n
    by_cases hp : P n
    · have hp' : ν.real {n} ≤ μ.real {n} := hp
      simp only [g, if_pos hp]
      nlinarith [(hf n).2]
    · have hp' : μ.real {n} < ν.real {n} := lt_of_not_ge hp
      simp only [g, if_neg hp, mul_zero, sub_self]
      nlinarith [(hf n).1]
  have hsum := Summable.tsum_le_tsum hpoint (hμf.sub hνf) (hμg.sub hνg)
  rw [hμf.tsum_sub hνf, hμg.tsum_sub hνg] at hsum
  have hμint := integral_countable (integrable_unit_test_nat μ f hf)
  have hνint := integral_countable (integrable_unit_test_nat ν f hf)
  have hμgint := integral_countable (integrable_unit_test_nat μ g hg)
  have hνgint := integral_countable (integrable_unit_test_nat ν g hg)
  simp only [smul_eq_mul] at hμint hνint hμgint hνgint
  rw [← hμint, ← hνint, ← hμgint, ← hνgint] at hsum
  have hμevent : (∫ n, g n ∂μ) = μ.real {n | P n} := by
    change (∫ n, ({n | P n} : Set ℕ).indicator 1 n ∂μ) = _
    exact integral_indicator_one (Set.to_countable _ |>.measurableSet)
  have hνevent : (∫ n, g n ∂ν) = ν.real {n | P n} := by
    change (∫ n, ({n | P n} : Set ℕ).indicator 1 n ∂ν) = _
    exact integral_indicator_one (Set.to_countable _ |>.measurableSet)
  rw [hμevent, hνevent] at hsum
  exact hsum.trans ((le_abs_self _).trans (h P))

theorem unitTestClose_of_event_error (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : ∀ P : ℕ → Prop, |μ.real {n | P n} - ν.real {n | P n}| ≤ ε) :
    UnitTestClose μ ν ε := by
  intro f hf
  apply abs_le.mpr
  constructor
  · have hsym : ∀ P : ℕ → Prop, |ν.real {n | P n} - μ.real {n | P n}| ≤ ε := by
      intro P
      simpa only [abs_sub_comm] using h P
    have hx := unit_test_upper_of_event_error ν μ hsym f hf
    linarith
  · exact unit_test_upper_of_event_error μ ν h f hf

theorem integerMarkLaw_periodic_test_close (π : MarkDensity) (hπ : marksDensities π)
    {K : ℕ} (hK : 1 ≤ K) :
    UnitTestClose (integerMarkLaw π hπ) (periodicMarkLaw K) (1 / (K : ℝ)) :=
  unitTestClose_of_event_error _ _ (integerMarkLaw_periodic_event_error π hπ hK)

theorem erdosBorwein_periodic_carryEven_error {K : ℕ} (hK : 1 ≤ K) (J : ℕ) :
    |prefixCarryEvenProbability
        (tauColumnLaw elementaryMarkDensity elementaryMarkDensity_spec) J -
      prefixCarryEvenProbability (compoundPoissonLaw (periodicMarkLaw K)) J| ≤
        (J : ℝ) / K := by
  simpa only [tauColumnLaw, mul_one_div] using
    (integerMarkLaw_periodic_test_close elementaryMarkDensity elementaryMarkDensity_spec hK).compoundPoisson.prefixCarryEven J

#print axioms unitTestClose_of_event_error
#print axioms integerMarkLaw_periodic_test_close
#print axioms erdosBorwein_periodic_carryEven_error

end
end LambertDigits.Certificates
