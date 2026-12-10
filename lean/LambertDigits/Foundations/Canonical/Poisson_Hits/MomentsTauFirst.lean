import LambertDigits.Poisson.Hits.MomentsTauLandings
import LambertDigits.Poisson.Hits.MomentsTauWeights
import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsTauBounds
import LambertDigits.Poisson.Hits.WindowMinusBound

/-!
# The actual first tau moment with target weights

The full source-weight sum includes all initial classes and all (d,j)
incidences. Its periodic mark mean has already been determined. The
weight-preserving comparison established here charges at most one for
each missing landing and yields Fλ=Qλ+o(J) for the actual model field.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

namespace TauArray

/-- The weighted loss is integrated against the original joint raw law,
without assuming independence of that law. -/
theorem model_weight_loss_mean (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) :
    0 ≤ sourcesWeightSum π Y η R hR s - K.law.mean
      (fun nz => weightStatistics π (modelListsPath Y η R hR (goodClass Y) s nz)) ∧
    sourcesWeightSum π Y η R hR s - K.law.mean
      (fun nz => weightStatistics π (modelListsPath Y η R hR (goodClass Y) s nz)) ≤
      (I Y η : ℝ) - K.law.mean
        (fun nz => hitsSum (modelListsPath Y η R hR (goodClass Y) s nz)) := by
  let W := fun nz => weightStatistics π (modelListsPath Y η R hR (goodClass Y) s nz)
  let T := fun nz => hitsSum (modelListsPath Y η R hR (goodClass Y) s nz)
  let C := sourcesWeightSum π Y η R hR s
  have hp (nz : ℕ × (Offset Y → ℕ)) : 0 ≤ C - W nz ∧ C - W nz ≤ I Y η - T nz :=
    path_weighted_loss Y η R hR hπ (goodClass Y) s _
  have hW : Summable (fun nz => K.law.mass nz * W nz) :=
    K.law.mean_summable_of_bound W (I Y η : ℝ)
      (fun _ => weight_statistics_nonneg hπ hR _)
      (fun nz => model_lists_path_weight_statistics_le Y η R hR (goodClass Y) s nz hπ)
  have hT : Summable (fun nz => K.law.mass nz * T nz) :=
    K.law.mean_summable_of_bound T (I Y η : ℝ)
      (fun _ => hits_sum_nonneg _)
      (fun _ => hits_sum_list_le_i Y η R hR (goodClass Y) s _)
  have hC := K.law.sum.summable.mul_right C
  have hI := K.law.sum.summable.mul_right (I Y η : ℝ)
  have hWle := K.law.mean_le_mean W (fun _ => C) hW hC
    (fun nz => by have := (hp nz).1; linarith)
  rw [K.law.mean_const] at hWle
  have hCT : Summable (fun nz => K.law.mass nz * (C + T nz)) := by
    simpa only [mul_add] using hC.add hT
  have hWI : Summable (fun nz => K.law.mass nz * (W nz + I Y η)) := by
    simpa only [mul_add] using hW.add hI
  have hle := K.law.mean_le_mean (fun nz => C + T nz) (fun nz => W nz + I Y η)
    hCT hWI (fun nz => by have := (hp nz).2; linarith)
  rw [K.law.mean_add (fun _ => C) T hC hT,
    K.law.mean_add W (fun _ => (I Y η : ℝ)) hW hI,
    K.law.mean_const, K.law.mean_const] at hle
  change 0 ≤ C - K.law.mean W ∧ C - K.law.mean W ≤ I Y η - K.law.mean T
  exact ⟨by linarith, by linarith⟩

/-- Summation under the original initial weights. -/
theorem model_weight_loss (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    0 ≤ (∑ s, initialWeight Y s * sourcesWeightSum π Y η R hR s) -
      (kernelField Y η R hR (goodClass Y) K).fTarget (fun _ => target π R) ∧
    (∑ s, initialWeight Y s * sourcesWeightSum π Y η R hR s) -
      (kernelField Y η R hR (goodClass Y) K).fTarget (fun _ => target π R) ≤
      (I Y η : ℝ) - modelAssemblyHits Y η R hR K := by
  have h0 := sum_nonneg (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_nonneg (initial_weight_nonneg Y s)
      (model_weight_loss_mean Y η R hR hπ s (K s)).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (model_weight_loss_mean Y η R hR hπ s (K s)).2 (initial_weight_nonneg Y s))
  have hF : (kernelField Y η R hR (goodClass Y) K).fTarget (fun _ => target π R) =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => weightStatistics π (modelListsPath Y η R hR (goodClass Y) s nz)) := by
    simpa only [arith_to_kernel_flambda, weightStatistics] using
      kernel_field_flambda_eq Y η R hR (goodClass Y) K π
  simp only [mul_sub, sum_sub_distrib] at h0 h1
  rw [← hF] at h0 h1
  rw [← sum_mul, initial_weight_sum, one_mul] at h1
  exact ⟨h0, h1⟩

end TauArray

/-- Explicit normalized loss costs; the target weights do not occur in them. -/
def tauFirstMomentLoss (Y η : ℝ) : ℝ :=
  ((I Y η : ℝ) - LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η) / I Y η + badClassMass Y +
    (∑ s, initialWeight Y s * deletionSum Y η s) / I Y η + poissonTailRate Y

/-- Finite weighted comparison of model and source, with explicit costs. -/
theorem tau_flambda_loss_le (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hI : 0 < I Y η) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hsmall : 2 * w Y ≤ x0 Y) :
    |(TauArray.kernelField Y η R hR (goodClass Y) K).fTarget
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) / I Y η -
      fullSourceWeight Y η R / I Y η| ≤ tauFirstMomentLoss Y η := by
  have hIpos : (0 : ℝ) < I Y η := by exact_mod_cast hI
  have hw := TauArray.model_weight_loss Y η R hR LambertDigits.Digits.Laws.elementaryMarkDensity_spec K
  rw [TauArray.sources_weight_sum_mean Y η R hR hdQ] at hw
  have ht := TauArray.central_number_le_assembly_hits_add_error Y η R hR K hdQ hsmall
    (poissonTailRate Y) (poissonTailRate_nonneg Y)
    (fun s i => by simpa only [poissonTailCut] using model_coupling_poisson_tail Y s (K s) i)
  calc
    _ = (fullSourceWeight Y η R -
      (TauArray.kernelField Y η R hR (goodClass Y) K).fTarget
        (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R)) / I Y η := by
      rw [← sub_div, abs_div, abs_of_pos hIpos, abs_sub_comm, abs_of_nonneg hw.1]
    _ ≤ ((I Y η : ℝ) - TauArray.modelAssemblyHits Y η R hR K) / I Y η :=
      div_le_div_of_nonneg_right hw.2 hIpos.le
    _ ≤ tauFirstMomentLoss Y η := by
      apply (div_le_iff₀ hIpos).2
      unfold tauFirstMomentLoss
      field_simp
      nlinarith

/-- The existing class, deletion and Poisson rates pay for the entire
weighted loss in the marked field. -/
theorem tau_first_moment_loss_tendsto :
    Tendsto (fun Y => tauFirstMomentLoss Y (1 / 2)) atTop (𝓝 0) := by
  have hI := minus_incidence_cell_ratio
  have hC := LambertDigits.Arithmetic.Model.MinusArray.central_normalization_tendsto (1 / 2)
    (by norm_num) (by norm_num)
  have hInv : Tendsto (fun Y => (J Y (1 / 2) : ℝ) / I Y (1 / 2)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hI.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hb0 := (hI.sub hC).div hI (by norm_num : (1 : ℝ) ≠ 0)
  norm_num only [sub_self, zero_div] at hb0
  have hb : Tendsto (fun Y =>
      ((I Y (1 / 2) : ℝ) - LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y (1 / 2)) /
        I Y (1 / 2)) atTop (𝓝 0) := by
    apply hb0.congr'
    filter_upwards [minus_cell_incidence_pos] with Y hJI
    have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
    change (((I Y (1 / 2) : ℝ) / J Y (1 / 2) -
      (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y (1 / 2) : ℝ) / J Y (1 / 2)) /
      ((I Y (1 / 2) : ℝ) / J Y (1 / 2))) = _
    field_simp
  have hd0 := (deletion_mass_tendsto_half (1 / 2) (by norm_num) (by norm_num)).mul hInv
  norm_num only [zero_mul] at hd0
  have hd : Tendsto (fun Y =>
      (∑ s, initialWeight Y s * deletionSum Y (1 / 2) s) / I Y (1 / 2)) atTop (𝓝 0) := by
    apply hd0.congr'
    filter_upwards [minus_cell_incidence_pos] with Y hJI
    have hJ : (J Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.1.ne'
    unfold deletionMass
    field_simp
  simpa only [tauFirstMomentLoss, add_zero] using
    ((hb.add badClassMass_tendsto).add hd).add poissonTailRate_tendsto

/-- The actual moment with target weights, not merely the total intensity:
Fλ/I converges to ∑γπγ² on every prescribed scale filter. -/
theorem tau_weighted_first_moment_sources
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    Tendsto (fun Y => (F Y).fTarget
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) / I Y (1 / 2)) l
      (𝓝 (∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2)) := by
  have hsource := (full_source_weight_tendsto (1 / 2) (by norm_num) (by norm_num) R hR).mono_left hl
  have habs : Tendsto (fun Y => |(F Y).fTarget
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) / I Y (1 / 2) -
      fullSourceWeight Y (1 / 2) R / I Y (1 / 2)|) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
      (tau_first_moment_loss_tendsto.mono_left hl)
    filter_upwards [hF, minus_cell_incidence_pos.filter_mono hl,
      eventually_poissonTailCut_lower.filter_mono hl,
      (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
      (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hJI hsmall hlam hnu
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    apply tau_flambda_loss_le Y (1 / 2) R hR K hJI.2 _ hsmall.1
    intro d hdword
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hdword)
      ((dilations_le hdword).trans
        (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
  have hdiff : Tendsto (fun Y => (F Y).fTarget
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) / I Y (1 / 2) -
      fullSourceWeight Y (1 / 2) R / I Y (1 / 2)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using habs
  simpa only [sub_add_cancel, zero_add] using hdiff.add hsource

/-- Equation (3.51) for the concrete marked model field. -/
theorem tau_weighted_first_moment
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    Tendsto (fun Y => ((F Y).fTarget
      (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R) -
      (F Y).qTarget (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R)) /
        (J Y (1 / 2) * TauArray.G R : ℕ)) l (𝓝 0) :=
  tau_first_moment_from_source_moment hl LambertDigits.Digits.Laws.elementaryMarkDensity R F
    (tau_weighted_first_moment_sources R hR hl F hF)

#print axioms tau_flambda_loss_le
#print axioms tau_first_moment_loss_tendsto
#print axioms tau_weighted_first_moment

end LambertDigits.Poisson.Hits
