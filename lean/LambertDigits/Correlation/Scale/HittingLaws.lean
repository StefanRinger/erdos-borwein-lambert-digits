import LambertDigits.Correlation.Scale.PairTransfer
import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenMinus
import LambertDigits.Foundations.Canonical.Poisson_Hits.JensenTau
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Sieve.Endpoints

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology

namespace LambertDigits.Correlation.Scale
set_option backward.isDefEq.respectTransparency false

private theorem minus_window_error_from_mean
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (hex : Tendsto (fun Y => max 0 (minusDeviation Y)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R)
      (fun _ _ => 1) (theta Y)) l (𝓝 0) := by
  refine window_error_tendsto_moments l
    (I := fun Y => I Y (1 / 2)) (c := codegree) (mStar := mStar)
    (fun Y => arithToKernel (F Y))
    (fun Y => arrayMultiplicity Y (1 / 2) (goodClass Y))
    1 R (1 / 2) 1 hR (by norm_num) (by exact_mod_cast hR) (by norm_num)
    (fun Y _ => windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R)
    (fun _ _ _ => 1) eta0 theta
    (minus_kernel_geometry_eventually hl F hF) ?_ ?_ ?_
    (minus_kernel_reference_eventually hBudget hProjektion hl F hF)
    (minus_kernel_window_scheme_eventually hl F hF R hR) ?_ ?_
    (minus_incidence_cell_ratio.mono_left hl)
    (minus_kernel_codegree_budget_tendsto hBudget hProjektion hl F hF)
    (minus_kernel_s2_star_tendsto hBudget hProjektion hl F hF)
    (minus_kernel_first_moment hl F hF)
    (by simpa only [arith_to_kernel_p2, arith_to_kernel_qlambda] using
      minus_pair_error_from_mean hl F hF hex)
  · exact (minus_cell_incidence_pos.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2.1)
  · exact Eventually.of_forall (fun _ _ _ => by norm_num)
  · exact Eventually.of_forall (fun _ _ _ => le_rfl)

private theorem minus_sources_poisson_error_from_mean
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (fun Y => max 0 (minusDeviation Y)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => minusSourcesPoissonError Y R (theta Y)) l (𝓝 0) := by
  have hF := (minus_model_family_eventually h26).filter_mono hl
  have hrest := minus_sources_window_error_tendsto hl minusModelFamily hF R hR theta
  have hmodel := minus_window_error_from_mean hBudget hProjektion hl minusModelFamily hF hex R hR theta
  apply squeeze_zero' (Eventually.of_forall fun Y =>
    minus_sources_poisson_error_nonneg Y R (theta Y)) _
      (by simpa only [add_zero] using hrest.add hmodel)
  filter_upwards [hF] with Y hFY
  obtain ⟨K, hK⟩ := hFY
  apply minus_sources_poisson_error_le
  intro s
  rw [hK]
  rfl

private theorem tau_sources_poisson_error_from_mean
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (fun Y => max 0 (tauDeviation R Y)) l (𝓝 0))
    (theta : ℝ → Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (fun Y => tauSourcesPoissonError Y R hR (theta Y)) l (𝓝 0) := by
  let F := fun Y => tauModelFamily Y R hR
  have hF := (tau_model_family_eventually h26 R hR).filter_mono hl
  have hmodel := tau_window_error_tendsto_moments hBudget hProjektion
    LambertDigits.Digits.Laws.elementaryMarkDensity_spec R hR hl F hF
    (tau_weighted_first_moment R hR hl F hF)
    (tau_pair_error_from_mean R hR hl F hF hex) (fun Y => tauWindowTheta R (theta Y))
  have hi := tau_inner_poisson_error_tendsto_of_model R hR hl F hF
    LambertDigits.Digits.Laws.elementaryMarkDensity theta hmodel
  have ha := tau_outside_window_mean_tendsto R hR hl (fun Y => tauWindowTheta R (theta Y))
  exact squeeze_zero' (Eventually.of_forall fun Y => tau_sources_poisson_error_nonneg Y R hR (theta Y))
    (Eventually.of_forall fun Y => tau_sources_poisson_error_le Y R hR (theta Y))
    (by simpa only [add_zero] using hi.add ha)

private theorem minus_dilation_error_from_mean
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hEx : Tendsto (fun Y => max 0 (minusDeviation Y)) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (LambertDigits.Digits.Laws.testMinus R theta)
      (D Y) Y (LambertDigits.Digits.Laws.poissonMinus R theta)) l (𝓝 0) := by
  have hsource := minus_sources_poisson_error_from_mean h26 hB hP hl hEx R hR (fun _ => theta)
  have hpos := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    LambertDigits.Probability.dilation_error_nonneg _ _ _ _)) ?_ (by simpa only [add_zero] using hsource.add hpos)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl] with Y hY hN hbreit
  apply minus_dilation_error_le Y hY (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hR
  omega

private theorem tau_dilation_error_from_mean
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hB : LambertDigits.Arithmetic.Model.kernelContractBudget) (hP : LambertDigits.Arithmetic.Model.kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (R : ℕ) (hR : 1 ≤ R)
    (hEx : Tendsto (fun Y => max 0 (tauDeviation R Y)) l (𝓝 0)) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    Tendsto (fun Y => LambertDigits.Probability.dilationError (LambertDigits.Digits.Laws.testTau R theta)
      (D Y) Y (LambertDigits.Digits.Laws.poissonTau LambertDigits.Digits.Laws.elementaryMarkDensity R theta)) l (𝓝 0) := by
  have hsource := tau_sources_poisson_error_from_mean h26 hB hP R hR hl hEx (fun _ => theta)
  have hpos := positions_error_full_tendsto.mono_left hl
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    LambertDigits.Probability.dilation_error_nonneg _ _ _ _)) ?_ (by simpa only [add_zero] using hsource.add hpos)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono hl,
    eventually_four_Q_le_N.filter_mono hl,
    (minus_window_width_eventually R).filter_mono hl] with Y hY hN hbreit
  apply tau_dilation_error_le Y hY (by linarith [Nat.cast_nonneg (α := ℝ) (Q Y)]) R hR
  omega

/-- Model windows, reconstruction, and undilation on the same scales. -/
theorem hitting_laws_from_collision (hK : collisionFromLog) :
    LambertDigits.Digits.Laws.hitLawTauScales LambertDigits.Digits.Laws.elementaryMarkDensity ∧
      LambertDigits.Digits.Laws.hitLawMinusScales := by
  obtain ⟨Y, hFull, hMinus, hTau⟩ := hK
  refine ⟨⟨Y, hFull, ?_⟩, ⟨Y, hFull, ?_⟩⟩
  · intro R hR θ
    exact undilation_on _ (fun m => le_of_eq (LambertDigits.Digits.Laws.norm_testTau R θ m)) Y _
      (tau_dilation_error_from_mean LambertDigits.Sieve.model_lemma26 LambertDigits.Probability.Coupling.core_budget_contract
        LambertDigits.Probability.Coupling.core_projection_contract inf_le_left R hR (hTau R hR) θ)
  · intro R hR θ
    exact undilation_on _ (fun m => le_of_eq (LambertDigits.Digits.Laws.norm_testMinus R θ m)) Y _
      (minus_dilation_error_from_mean LambertDigits.Sieve.model_lemma26 LambertDigits.Probability.Coupling.core_budget_contract
        LambertDigits.Probability.Coupling.core_projection_contract inf_le_left hMinus R (by omega) θ)

#check @hitting_laws_from_collision
#print axioms hitting_laws_from_collision
#print axioms minus_window_error_from_mean
#print axioms minus_sources_poisson_error_from_mean
#print axioms tau_sources_poisson_error_from_mean
#print axioms minus_dilation_error_from_mean
#print axioms tau_dilation_error_from_mean

end LambertDigits.Correlation.Scale
