import LambertDigits.Arithmetic.Model.ModelParameterAdapter
import LambertDigits.Arithmetic.Model.CouplingLift
import LambertDigits.Arithmetic.Model.ModelErrorUniform

/-! # From Lemma to the joint model actually used

The count vector coupling is lifted to the actual natural source.
Its entire Poisson marginal and entire error probability are preserved
exactly. The uniform model thresholds are then connected with the
established paper parameters.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Arithmetic.Model
open PaperParameter

set_option backward.isDefEq.respectTransparency false

/-- The entire model transfer for one fixed actual initial class. -/
def modelCouplingFromCounters (Y : ℝ) (s : Fin (Q Y))
    (hN : 2 * (Q Y : ℝ) ≤ N Y)
    (C : ModelImport.CountCoupling
      (N Y) (lambda Y) (Q Y) (candidates Y) (meanPrimes Y) s) :
    ModelCoupling Y s := by
  let f : ℕ → (Offset Y → ℕ) :=
    fun n t => meanCount Y n t.val
  have hC : ∀ v : Offset Y → ℕ, (∑' z, C.law.mass (v, z)) =
      (fiberCount (classSample Y s) f v : ℝ) / (classSample Y s).card := by
    intro v
    simpa only [ModelImport.count_fiber_paper_eq,
      ModelImport.sample_paper_eq_class_sample, fiberCount, f] using C.arith_marginal v
  let H := uniformFiberLift (classSample Y s)
    (class_sample_nonempty Y s hN) f C.law hC
  refine {
    law := H.law
    arith_marginal := ?_
    poisson_marginal := ?_
    error := ?_ }
  · intro n
    simpa only [sampleWeight, one_div] using H.firstMarginalDistribution n
  · intro z
    rw [H.second_marginal_distribution, C.poisson_marginal,
      ModelImport.mean_paper_eq_poisson_mean]
  · have he := H.event_equal
      (fun vz : (Offset Y → ℕ) × (Offset Y → ℕ) => ∃ t, vz.1 t ≠ vz.2 t)
    have he' : (∑' nz, if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
        then H.law.mass nz else 0) =
        ∑' vz, if (∃ t : Offset Y, vz.1 t ≠ vz.2 t) then C.law.mass vz else 0 := by
      convert he using 1
      · unfold DiscreteDistribution.eventMass
        apply tsum_congr
        intro nz
        by_cases h : ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t
        · simp [f, h]
        · simp [f, h]
      · unfold DiscreteDistribution.eventMass
        apply tsum_congr
        intro vz
        by_cases h : ∃ t : Offset Y, vz.1 t ≠ vz.2 t
        · simp [h]
        · simp [h]
    exact he'.trans_le C.error

/-- The general uniform single-color form of Lemma implies exactly
the existing specialized model contract. No additional assumption about
the source, remainder variables or conditional independence is needed.
-/
theorem model_lemma26_of_uniform (hModell : modelLemma26Uniform) : modelLemma26 := by
  obtain ⟨YM, _hYM, hM⟩ := model_count_coupling_threshold hModell
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ s : Fin (Q Y), Nonempty (ModelCoupling Y s) := by
    filter_upwards [eventually_ge_atTop YM, eventually_four_Q_le_N] with Y hY hN
    intro s
    obtain ⟨C⟩ := hM Y hY s
    have hN2 : 2 * (Q Y : ℝ) ≤ N Y := by
      have hQ : (0 : ℝ) ≤ Q Y := Nat.cast_nonneg _
      linarith
    exact ⟨modelCouplingFromCounters Y s hN2 C⟩
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y1, le_max_left _ _,
    fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

/-- Even at the concrete scales, the literal analytic appendix error is
uniformly bounded by 3/λ⁴ and hence by the 4/λ⁴ used in the contract. -/
theorem model_error_paper_threshold :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      modelErrorAppendix (N Y) (lambda Y) ≤ 3 / lambda Y ^ 4 := by
  exact model_error_scales_threshold N lambda N_tendsto lambda_tendsto
    eventually_lambda_le_two_log_log_N

#print axioms modelCouplingFromCounters
#print axioms model_lemma26_of_uniform
#print axioms model_error_paper_threshold

end LambertDigits.Arithmetic.Model
