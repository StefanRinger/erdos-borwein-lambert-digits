import LambertDigits.Arithmetic.Model.Assumptions
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-!
# Uniform application of the general model theorem

The scale N and parameter ξ grow together. The threshold in the
general input is therefore uniform in both parameters; a theorem
only for each previously fixed ξ would not suffice here.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model
open PaperParameter

/-- All side conditions of the single-color Lemma input are met
simultaneously at the concrete paper parameters. The output is still a
count vector coupling; lifting to n is a separate elementary adapter.
-/
theorem model_count_coupling_threshold (hModell : modelLemma26Uniform) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ s : Fin (Q Y), Nonempty (ModelImport.CountCoupling
        (N Y) (lambda Y) (Q Y) (candidates Y) (meanPrimes Y) s) := by
  obtain ⟨N0, xi0, _hN0, _hxi0, hUniform⟩ := hModell
  obtain ⟨YP, _hYP, hParam⟩ := lemma26_parameter_threshold
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ s : Fin (Q Y), Nonempty (ModelImport.CountCoupling
        (N Y) (lambda Y) (Q Y) (candidates Y) (meanPrimes Y) s) := by
    filter_upwards [eventually_ge_atTop YP, N_tendsto.eventually_ge_atTop N0,
      lambda_tendsto.eventually_ge_atTop xi0] with Y hYP hN hxi
    obtain ⟨_hlam, hQ, hQN, hlog, hT, hdiam, hP⟩ := hParam Y hYP
    exact hUniform (N Y) (lambda Y) hN hxi hlog (Q Y) hQ hQN
      (candidates Y) (meanPrimes Y) hT hdiam hP
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y1, le_max_left _ _,
    fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

#print axioms model_count_coupling_threshold

end LambertDigits.Arithmetic.Model
