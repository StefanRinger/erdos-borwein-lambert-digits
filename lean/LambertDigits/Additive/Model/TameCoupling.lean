import LambertDigits.Additive.Model.TameCandidates
import LambertDigits.Arithmetic.Model.CouplingLift
import LambertDigits.Sieve.Endpoints

/-! # The joint model on the enlarged candidate set

The already established uniform Lemma supplies the count coupling.
The existing uniform fiber lift returns it to the actual source.
Both marginals and the total error are preserved exactly. The threshold
may depend on the fixed tame parameter C.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model.TameParameters

open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter

set_option backward.isDefEq.respectTransparency false

/-- Joint law of the actual source and the whole independent
Poisson field on the C-dependent candidate set. -/
structure ModelCoupling (C : ℕ) (Y : ℝ) (s : Fin (Q Y)) where
  law : DiscreteDistribution (ℕ × (Offset C Y → ℕ))
  arith_marginal : ∀ n, (∑' z, law.mass (n, z)) = sampleWeight Y s n
  poisson_marginal : ∀ z, (∑' n, law.mass (n, z)) =
    ∏ t : Offset C Y, poissonMass (poissonMean Y) (z t)
  error : (∑' nz, if (∃ t : Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t)
    then law.mass nz else 0) ≤ 4 / lambda Y ^ 4

/-- The new candidate set does not change the arithmetic coordinate. -/
theorem count_eq_mean_count (C : ℕ) (Y : ℝ) (n : ℕ) (t : Offset C Y) :
    ModelImport.count (candidates C Y) (meanPrimes Y) n t =
      meanCount Y n t.val := rfl

theorem count_fiber_eq (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (v : Offset C Y → ℕ) :
    ModelImport.countFiber (N Y) (Q Y) (candidates C Y)
      (meanPrimes Y) s v =
      (classSample Y s).filter (fun n =>
        (fun t : Offset C Y => meanCount Y n t.val) = v) := by
  unfold ModelImport.countFiber
  rw [ModelImport.sample_paper_eq_class_sample]
  rfl

/-- Lifting the entire count pair, without summing errors
for individual coordinates. -/
def modelCouplingFromCounters (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (Z : ModelImport.CountCoupling
      (N Y) (lambda Y) (Q Y) (candidates C Y) (meanPrimes Y) s) :
    ModelCoupling C Y s := by
  let f : ℕ → (Offset C Y → ℕ) := fun n t => meanCount Y n t.val
  have hZ : ∀ v : Offset C Y → ℕ, (∑' z, Z.law.mass (v, z)) =
      (fiberCount (classSample Y s) f v : ℝ) / (classSample Y s).card := by
    intro v
    simpa only [count_fiber_eq, ModelImport.sample_paper_eq_class_sample,
      fiberCount, f] using Z.arith_marginal v
  let H := uniformFiberLift (classSample Y s)
    (class_sample_nonempty Y s hN) f Z.law hZ
  refine {
    law := H.law
    arith_marginal := ?_
    poisson_marginal := ?_
    error := ?_ }
  · intro n
    simpa only [sampleWeight, one_div] using H.firstMarginalDistribution n
  · intro z
    rw [H.second_marginal_distribution, Z.poisson_marginal,
      ModelImport.mean_paper_eq_poisson_mean]
  · have he := H.event_equal
      (fun vz : (Offset C Y → ℕ) × (Offset C Y → ℕ) => ∃ t, vz.1 t ≠ vz.2 t)
    have he' : (∑' nz, if (∃ t : Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t)
        then H.law.mass nz else 0) =
        ∑' vz, if (∃ t : Offset C Y, vz.1 t ≠ vz.2 t) then Z.law.mass vz else 0 := by
      convert he using 1
      · unfold DiscreteDistribution.eventMass
        apply tsum_congr
        intro nz
        by_cases h : ∃ t : Offset C Y, meanCount Y nz.1 t.val ≠ nz.2 t
        · simp [f, h]
        · simp [f, h]
      · unfold DiscreteDistribution.eventMass
        apply tsum_congr
        intro vz
        by_cases h : ∃ t : Offset C Y, vz.1 t ≠ vz.2 t
        · simp [h]
        · simp [h]
    exact he'.trans_le Z.error

/-- The established uniform sieve lemma holds for all sufficiently
large real scales with the new candidates. The required model existence and assumptions are established.
-/
theorem model_count_coupling_threshold (C : ℕ) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ s : Fin (Q Y), Nonempty (ModelImport.CountCoupling
        (N Y) (lambda Y) (Q Y) (candidates C Y) (meanPrimes Y) s) := by
  obtain ⟨N0, xi0, _hN0, _hxi0, hUniform⟩ := LambertDigits.Sieve.model_lemma26_uniform
  obtain ⟨YP, _hYP, hParam⟩ := lemma26_parameter_threshold C
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ s : Fin (Q Y), Nonempty (ModelImport.CountCoupling
        (N Y) (lambda Y) (Q Y) (candidates C Y) (meanPrimes Y) s) := by
    filter_upwards [eventually_ge_atTop YP, N_tendsto.eventually_ge_atTop N0,
      lambda_tendsto.eventually_ge_atTop xi0] with Y hYP hN hxi
    obtain ⟨_hlam, hQ, hQN, hlog, hT, hdiam, hP⟩ := hParam Y hYP
    exact hUniform (N Y) (lambda Y) hN hxi hlog (Q Y) hQ hQN
      (candidates C Y) (meanPrimes Y) hT hdiam hP
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y1, le_max_left _ _, fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

/-- The full source-Poisson model with total error 4/lambda^4 exists
at all large real scales, uniformly in the initial class. -/
theorem model_coupling_threshold (C : ℕ) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ s : Fin (Q Y), Nonempty (ModelCoupling C Y s) := by
  obtain ⟨YM, _hYM, hM⟩ := model_count_coupling_threshold C
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ s : Fin (Q Y), Nonempty (ModelCoupling C Y s) := by
    filter_upwards [eventually_ge_atTop YM, eventually_four_Q_le_N] with Y hY hN
    intro s
    obtain ⟨Z⟩ := hM Y hY s
    have hN2 : 2 * (Q Y : ℝ) ≤ N Y := by
      have hQ : (0 : ℝ) ≤ Q Y := Nat.cast_nonneg _
      linarith
    exact ⟨modelCouplingFromCounters C Y s hN2 Z⟩
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y1, le_max_left _ _, fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

#print axioms modelCouplingFromCounters
#print axioms model_count_coupling_threshold
#print axioms model_coupling_threshold

end LambertDigits.Additive.Model.TameParameters
