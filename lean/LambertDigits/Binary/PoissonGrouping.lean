import LambertDigits.Binary.PoissonCircleGeneral
import LambertDigits.Digits.Laws.LogCircle

/-!
# Countable regrouping of actual Poisson circle laws

The proof transports the absolute circle-norm budget and the absolutely
convergent characteristic exponent through the same countable fibers.
Equality of all Fourier coefficients determines the finite circle measure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

/-- The existing circle Fourier convergence theorem also gives uniqueness. -/
theorem circleMeasure_eq_of_fourier (μ ν : Measure UnitAddCircle)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : ℤ, circleFourier μ k = circleFourier ν k) : μ = ν := by
  let μf : FiniteMeasure UnitAddCircle := ⟨μ, inferInstance⟩
  let νf : FiniteMeasure UnitAddCircle := ⟨ν, inferInstance⟩
  have ht : Tendsto (fun _ : ℕ => μf) atTop (𝓝 νf) := by
    apply finiteMeasure_tendsto_of_circleFourier
    intro k
    change Tendsto (fun _ : ℕ => circleFourier μ k) atTop (𝓝 (circleFourier ν k))
    rw [h k]
    exact tendsto_const_nhds
  exact congrArg (fun η : FiniteMeasure UnitAddCircle => (η : Measure UnitAddCircle))
    (tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ => μf) atTop (𝓝 μf)) ht)

theorem phaseChar_int_mul_eq_of_circle_eq (h : ℤ) {x y : ℝ}
    (hxy : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    phaseChar ((h : ℝ) * x) = phaseChar ((h : ℝ) * y) := by
  rw [← circlePhase_coe, ← circlePhase_coe, hxy]

theorem weighted_circleNorm_eq (r : ℝ≥0) {x y : ℝ}
    (hxy : r = 0 ∨ (x : UnitAddCircle) = (y : UnitAddCircle)) :
    (r : ℝ) * ‖(x : UnitAddCircle)‖ = (r : ℝ) * ‖(y : UnitAddCircle)‖ := by
  rcases hxy with hr | hxy
  · simp [hr]
  · rw [hxy]

theorem weighted_phaseChar_eq (r : ℝ≥0) (h : ℤ) {x y : ℝ}
    (hxy : r = 0 ∨ (x : UnitAddCircle) = (y : UnitAddCircle)) :
    (r : ℂ) * (phaseChar ((h : ℝ) * x) - 1) =
      (r : ℂ) * (phaseChar ((h : ℝ) * y) - 1) := by
  rcases hxy with hr | hxy
  · simp [hr]
  · rw [phaseChar_int_mul_eq_of_circle_eq h hxy]

/-- Null-intensity coordinates and integer changes of individual jumps do not alter the law. -/
theorem poissonCircleLaw_congr {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (x y : ι → ℝ)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(x i : UnitAddCircle)‖))
    (hxy : ∀ i, rate i = 0 ∨ (x i : UnitAddCircle) = (y i : UnitAddCircle)) :
    poissonCircleLaw rate x = poissonCircleLaw rate y := by
  have hm' : Summable (fun i => (rate i : ℝ) * ‖(y i : UnitAddCircle)‖) :=
    hm.congr (fun i => weighted_circleNorm_eq _ (hxy i))
  apply circleMeasure_eq_of_fourier
  intro h
  rw [poissonCircleLaw_fourier rate x hm h, poissonCircleLaw_fourier rate y hm' h]
  congr 1
  exact tsum_congr (fun i => weighted_phaseChar_eq _ h (hxy i))

/-- The moment budget transfers through arbitrary countable aggregation fibers. -/
theorem poisson_grouped_circleMoment {ι κ : Type*}
    (rate : ι → ℝ≥0) (jump : ι → ℝ) (groupRate : κ → ℝ≥0) (groupJump : κ → ℝ)
    (label : ι → κ)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hjump : ∀ i, rate i = 0 ∨
      (jump i : UnitAddCircle) = (groupJump (label i) : UnitAddCircle))
    (hrate : ∀ k, (groupRate k : ℝ) =
      ∑' i : label ⁻¹' {k}, (rate i : ℝ)) :
    HasSum (fun k => (groupRate k : ℝ) * ‖(groupJump k : UnitAddCircle)‖)
      (∑' i, (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖) := by
  apply (hm.hasSum.tsum_fiberwise label).congr_fun
  intro k
  symm
  calc
    (∑' i : label ⁻¹' {k}, (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖) =
        ∑' i : label ⁻¹' {k}, (rate i : ℝ) * ‖(groupJump k : UnitAddCircle)‖ := by
      apply tsum_congr
      intro i
      have hi : label i = k := i.property
      simpa only [hi] using weighted_circleNorm_eq (rate i) (hjump i)
    _ = _ := by rw [tsum_mul_right, ← hrate k]

/-- Absolute characteristic exponents are unchanged by the same aggregation. -/
theorem poisson_grouped_fourierExponent {ι κ : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ) (groupRate : κ → ℝ≥0) (groupJump : κ → ℝ)
    (label : ι → κ)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hjump : ∀ i, rate i = 0 ∨
      (jump i : UnitAddCircle) = (groupJump (label i) : UnitAddCircle))
    (hrate : ∀ k, (groupRate k : ℝ) =
      ∑' i : label ⁻¹' {k}, (rate i : ℝ)) (h : ℤ) :
    (∑' k, (groupRate k : ℂ) * (phaseChar ((h : ℝ) * groupJump k) - 1)) =
      ∑' i, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1) := by
  apply HasSum.tsum_eq
  apply ((poissonCircleFourierTerm_summable rate jump hm h).hasSum.tsum_fiberwise label).congr_fun
  intro k
  symm
  calc
    (∑' i : label ⁻¹' {k}, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) =
        ∑' i : label ⁻¹' {k}, (rate i : ℂ) * (phaseChar ((h : ℝ) * groupJump k) - 1) := by
      apply tsum_congr
      intro i
      have hi : label i = k := i.property
      simpa only [hi] using weighted_phaseChar_eq (rate i) h (hjump i)
    _ = _ := by
      rw [tsum_mul_right, ← Complex.ofReal_tsum, ← hrate k]

/-- The actual infinite-product laws agree after countable Poisson superposition. -/
theorem poissonCircleLaw_grouped {ι κ : Type*} [Countable ι] [Countable κ]
    (rate : ι → ℝ≥0) (jump : ι → ℝ) (groupRate : κ → ℝ≥0) (groupJump : κ → ℝ)
    (label : ι → κ)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hjump : ∀ i, rate i = 0 ∨
      (jump i : UnitAddCircle) = (groupJump (label i) : UnitAddCircle))
    (hrate : ∀ k, (groupRate k : ℝ) =
      ∑' i : label ⁻¹' {k}, (rate i : ℝ)) :
    poissonCircleLaw rate jump = poissonCircleLaw groupRate groupJump := by
  have hm' := (poisson_grouped_circleMoment rate jump groupRate groupJump label hm hjump hrate).summable
  apply circleMeasure_eq_of_fourier
  intro h
  rw [poissonCircleLaw_fourier rate jump hm h,
    poissonCircleLaw_fourier groupRate groupJump hm' h,
    poisson_grouped_fourierExponent rate jump groupRate groupJump label hm hjump hrate h]

/-- A bijective relabeling of all countable coordinates preserves the law. -/
theorem poissonCircleLaw_reindex {ι κ : Type*} [Countable ι] [Countable κ]
    (rate : ι → ℝ≥0) (jump : ι → ℝ) (e : κ ≃ ι)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖)) :
    poissonCircleLaw (rate ∘ e) (jump ∘ e) = poissonCircleLaw rate jump := by
  have hm' := hm.comp_injective e.injective
  apply circleMeasure_eq_of_fourier
  intro h
  change circleFourier (poissonCircleLaw (fun i => rate (e i)) (fun i => jump (e i))) h = _
  rw [poissonCircleLaw_fourier _ _ hm' h, poissonCircleLaw_fourier _ _ hm h]
  congr 1
  exact e.tsum_eq (fun i : ι => (rate i : ℂ) *
    (phaseChar ((h : ℝ) * jump i) - 1))

/-- Changing the rates of zero circle jumps has no effect on the law. -/
theorem poissonCircleLaw_rate_congr {ι : Type*} [Countable ι]
    (rate other : ι → ℝ≥0) (jump : ι → ℝ)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hr : ∀ i, rate i = other i ∨ (jump i : UnitAddCircle) = 0) :
    poissonCircleLaw rate jump = poissonCircleLaw other jump := by
  have heq (i : ι) : (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖ =
      (other i : ℝ) * ‖(jump i : UnitAddCircle)‖ := by
    rcases hr i with hi | hi
    · rw [hi]
    · simp [hi]
  have hm' := hm.congr heq
  apply circleMeasure_eq_of_fourier
  intro h
  rw [poissonCircleLaw_fourier _ _ hm h, poissonCircleLaw_fourier _ _ hm' h]
  apply congrArg Complex.exp
  apply tsum_congr
  intro i
  rcases hr i with hi | hi
  · rw [hi]
  · have hc : phaseChar ((h : ℝ) * jump i) = 1 := by
      simpa only [mul_zero, phaseChar_zero] using phaseChar_int_mul_eq_of_circle_eq h hi
    simp [hc]

/-- Coordinates of zero rate or zero circle jump can be deleted, including an infinite family. -/
theorem poissonCircleLaw_restrict {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ) (s : Set ι)
    (hm : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hz : ∀ i, i ∉ s → rate i = 0 ∨ (jump i : UnitAddCircle) = 0) :
    poissonCircleLaw rate jump = poissonCircleLaw (fun i : s => rate i) (fun i : s => jump i) := by
  have hm' := hm.subtype (· ∈ s)
  apply circleMeasure_eq_of_fourier
  intro h
  rw [poissonCircleLaw_fourier _ _ hm h, poissonCircleLaw_fourier _ _ hm' h]
  apply congrArg Complex.exp
  have hs := poissonCircleFourierTerm_summable rate jump hm h
  have hzero : (∑' i : ↥sᶜ, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1)) = 0 := by
    have hzterm : ∀ i : ↥sᶜ, (rate i : ℂ) * (phaseChar ((h : ℝ) * jump i) - 1) = 0 := by
      intro i
      rcases hz i i.property with hi | hi
      · simp [hi]
      · have hc : phaseChar ((h : ℝ) * jump i) = 1 := by
          simpa only [mul_zero, phaseChar_zero] using phaseChar_int_mul_eq_of_circle_eq h hi
        simp [hc]
    simp only [hzterm, tsum_zero]
  rw [← hs.tsum_subtype_add_tsum_subtype_compl s, hzero, add_zero]

#print axioms circleMeasure_eq_of_fourier
#print axioms poissonCircleLaw_congr
#print axioms poisson_grouped_circleMoment
#print axioms poisson_grouped_fourierExponent
#print axioms poissonCircleLaw_grouped
#print axioms poissonCircleLaw_reindex
#print axioms poissonCircleLaw_rate_congr
#print axioms poissonCircleLaw_restrict

end LambertDigits.Binary
