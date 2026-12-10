import LambertDigits.Foundations.Canonical.LambertDigits.Sieve.Shared.Excess
import LambertDigits.Probability.LogScalesPaper

/-! # The final step of Proposition: concrete absolute errors

The errors defined here are absolute
deviations; they dominate the positive excess of the shared interface.
All parameters of the dilation mean are evaluated at the outer scale `Y`.
-/
noncomputable section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical ENNReal

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- The full finite dilation mean, with exactly the shared normalization
and source argument `D(Y) * Y / d`. -/
def dilationMean (G : ℝ → ℝ) (Y : ℝ) : ℝ :=
  (∑ d ∈ LambertDigits.Arithmetic.Model.PaperArray.fullWords Y,
    G ((LambertDigits.Arithmetic.Model.PaperParameter.D Y : ℝ) * Y / d)) /
      ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ)

/-- Absolute integrated collision deviation for the minus case. -/
def absoluteMinus (u : ℝ) : ℝ := |LambertDigits.Arithmetic.Model.Cminus u - 1 / 2|

/-- Absolute integrated collision deviation for the plus case. -/
def absolutePlus (u : ℝ) : ℝ := |LambertDigits.Arithmetic.Model.Cplus u - 1 / 2|

/-- Absolute integrated collision deviation summed over all mark classes
for a fixed `R`. -/
def absoluteTau (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (u : ℝ) : ℝ :=
  ∑ γ : LambertDigits.Digits.Laws.OddResidue R, |LambertDigits.Sieve.Shared.Ctau R γ u - (π R γ) ^ 2 / 2|

theorem absolute_minus_nonneg (u : ℝ) : 0 ≤ absoluteMinus u := abs_nonneg _
theorem absolute_plus_nonneg (u : ℝ) : 0 ≤ absolutePlus u := abs_nonneg _
theorem absolute_tau_nonneg (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (u : ℝ) :
    0 ≤ absoluteTau π R u := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem dilation_mean_nonneg {G : ℝ → ℝ} (hG : ∀ u, 0 ≤ G u) (Y : ℝ) :
    0 ≤ dilationMean G Y := by
  unfold dilationMean
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => hG _)) (Nat.cast_nonneg _)

theorem excess_minus_nonneg (Y : ℝ) : 0 ≤ LambertDigits.Sieve.Shared.excessMinus Y := by
  unfold LambertDigits.Sieve.Shared.excessMinus
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_left _ _)) (Nat.cast_nonneg _)

theorem excess_plus_nonneg (Y : ℝ) : 0 ≤ LambertDigits.Sieve.Shared.excessPlus Y := by
  unfold LambertDigits.Sieve.Shared.excessPlus
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => le_max_left _ _)) (Nat.cast_nonneg _)

theorem excess_tau_nonneg (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (Y : ℝ) :
    0 ≤ LambertDigits.Sieve.Shared.excessTau π R Y := by
  unfold LambertDigits.Sieve.Shared.excessTau
  exact div_nonneg (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => le_max_left _ _))) (Nat.cast_nonneg _)

/-- Positive excess is at most absolute deviation, before and after the
full dilation mean; no individual summand is selected. -/
theorem excess_minus_le_absolute (Y : ℝ) :
    LambertDigits.Sieve.Shared.excessMinus Y ≤ dilationMean absoluteMinus Y := by
  unfold LambertDigits.Sieve.Shared.excessMinus dilationMean absoluteMinus
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun _ _ => max_le (abs_nonneg _) (le_abs_self _))

theorem excess_plus_le_absolute (Y : ℝ) :
    LambertDigits.Sieve.Shared.excessPlus Y ≤ dilationMean absolutePlus Y := by
  unfold LambertDigits.Sieve.Shared.excessPlus dilationMean absolutePlus
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun _ _ => max_le (abs_nonneg _) (le_abs_self _))

theorem excess_tau_le_absolute (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (Y : ℝ) :
    LambertDigits.Sieve.Shared.excessTau π R Y ≤ dilationMean (absoluteTau π R) Y := by
  unfold LambertDigits.Sieve.Shared.excessTau dilationMean absoluteTau
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun _ _ =>
    Finset.sum_le_sum (fun _ _ => max_le (abs_nonneg _) (le_abs_self _)))

private theorem measurable_sourceFloors :
    Measurable (fun u : ℝ => (⌊u⌋₊, ⌊2 * u⌋₊)) := by
  fun_prop

theorem measurable_Cminus : Measurable LambertDigits.Arithmetic.Model.Cminus := by
  let f : ℕ × ℕ → ℝ := fun p => (LambertDigits.Arithmetic.Model.intervalCollisionCountMinus p.1 p.2 : ℝ)
  have hf : Measurable f := measurable_of_countable f
  have hm := hf.comp measurable_sourceFloors
  change Measurable (fun u : ℝ => f (⌊u⌋₊, ⌊2 * u⌋₊) / u)
  exact hm.div measurable_id

theorem measurable_Cplus : Measurable LambertDigits.Arithmetic.Model.Cplus := by
  let f : ℕ × ℕ → ℝ := fun p => (LambertDigits.Arithmetic.Model.intervalCollisionCount p.1 p.2 : ℝ)
  have hf : Measurable f := measurable_of_countable f
  have hm := hf.comp measurable_sourceFloors
  change Measurable (fun u : ℝ => f (⌊u⌋₊, ⌊2 * u⌋₊) / u)
  exact hm.div measurable_id

theorem measurable_Ctau (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Measurable (LambertDigits.Sieve.Shared.Ctau R γ) := by
  let f : ℕ × ℕ → ℝ := fun p =>
    ((LambertDigits.Sieve.Shared.tauCollisionPairs R γ (Finset.Ioc p.1 p.2)).card : ℝ)
  have hf : Measurable f := measurable_of_countable f
  have hm := hf.comp measurable_sourceFloors
  change Measurable (fun u : ℝ => f (⌊u⌋₊, ⌊2 * u⌋₊) / u)
  exact hm.div measurable_id

theorem measurable_absolute_minus : Measurable absoluteMinus := by
  change Measurable (fun u : ℝ => |LambertDigits.Arithmetic.Model.Cminus u - 1 / 2|)
  have h : Measurable (fun u : ℝ => LambertDigits.Arithmetic.Model.Cminus u - 1 / 2) :=
    measurable_Cminus.sub measurable_const
  simpa only [Real.norm_eq_abs] using h.norm

theorem measurable_absolute_plus : Measurable absolutePlus := by
  change Measurable (fun u : ℝ => |LambertDigits.Arithmetic.Model.Cplus u - 1 / 2|)
  have h : Measurable (fun u : ℝ => LambertDigits.Arithmetic.Model.Cplus u - 1 / 2) :=
    measurable_Cplus.sub measurable_const
  simpa only [Real.norm_eq_abs] using h.norm

theorem measurable_absolute_tau (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) :
    Measurable (absoluteTau π R) := by
  apply Finset.measurable_sum
  intro γ hγ
  have h : Measurable (fun u : ℝ => LambertDigits.Sieve.Shared.Ctau R γ u - (π R γ) ^ 2 / 2) :=
    (measurable_Ctau R γ).sub measurable_const
  simpa only [Real.norm_eq_abs] using h.norm

theorem measurable_paperD : Measurable LambertDigits.Arithmetic.Model.PaperParameter.D := by
  unfold LambertDigits.Arithmetic.Model.PaperParameter.D LambertDigits.Arithmetic.Model.PaperParameter.nu LambertDigits.Arithmetic.Model.PaperParameter.lambda
  fun_prop

/-- The integer upper dilation bound produces only a countable
measurable case distinction. -/
theorem measurable_dilation_mean {G : ℝ → ℝ} (hG : Measurable G) :
    Measurable (dilationMean G) := by
  let F : ℕ × ℝ → ℝ := fun p =>
    (∑ d ∈ Finset.Ioc (p.1 / 2) p.1, G ((p.1 : ℝ) * p.2 / d)) /
      ((Finset.Ioc (p.1 / 2) p.1).card : ℝ)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro D
    dsimp only [F]
    apply Measurable.div _ measurable_const
    apply Finset.measurable_sum
    intro d hd
    exact hG.comp ((measurable_const.mul measurable_id).div_const (d : ℝ))
  change Measurable (fun Y : ℝ => F (LambertDigits.Arithmetic.Model.PaperParameter.D Y, Y))
  exact hF.comp (measurable_paperD.prodMk measurable_id)

/-- The already established core statement of Lemma (under the alias
`lemma_3_15` in `Endpoints`), with exactly the shared scale convention.
Intersection with `[2,∞)` does not change exceptional mass on `[2,X]`.
-/
theorem common_logFull_scales {F : ℕ → ℝ → ℝ}
    (hFm : ∀ R, Measurable (F R)) (hF0 : ∀ R u, 0 ≤ F R u)
    (hsmall : LambertDigits.Probability.logScalesPaperSmall F) :
    ∃ 𝒴 : Set ℝ, LambertDigits.Digits.Laws.LogFullScaleSet 𝒴 ∧
      ∀ R, Tendsto (F R) (atTop ⊓ 𝓟 𝒴) (𝓝 0) := by
  obtain ⟨𝒴, hYm, hYd, hYlim⟩ := LambertDigits.Probability.lemma3_15_paper hFm hF0 hsmall
  refine ⟨𝒴 ∩ Set.Ici 2, ⟨hYm.inter measurableSet_Ici, Set.inter_subset_right, ?_⟩, ?_⟩
  · have heq (X : ℝ) : Set.Icc 2 X \ (𝒴 ∩ Set.Ici 2) = Set.Icc 2 X \ 𝒴 := by
      ext u
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici]
      tauto
    simpa only [LambertDigits.Probability.logDensityOneFromTwo, LambertDigits.Probability.logScalesExceptionFromTwo,
      heq, one_div] using hYd
  · intro R
    exact (hYlim R).mono_left
      (inf_le_inf_left _ (Filter.principal_mono.mpr Set.inter_subset_left))

/-- Even a single scalar error is selected as a constant countable family;
the same normalization also applies in the minus case. -/
theorem excess_minus_of_absolute_window
    (hsmall : LambertDigits.Probability.logScalesPaperSmall (fun _ => dilationMean absoluteMinus)) :
    LambertDigits.Sieve.Shared.hasVanishingMinusExcess := by
  obtain ⟨𝒴, hY, hlim⟩ := common_logFull_scales
    (fun _ => measurable_dilation_mean measurable_absolute_minus)
    (fun _ => dilation_mean_nonneg absolute_minus_nonneg) hsmall
  exact ⟨𝒴, hY, squeeze_zero excess_minus_nonneg excess_minus_le_absolute (hlim 0)⟩

theorem excess_plus_of_absolute_window
    (hsmall : LambertDigits.Probability.logScalesPaperSmall (fun _ => dilationMean absolutePlus)) :
    LambertDigits.Sieve.Shared.hasVanishingPlusExcess := by
  obtain ⟨𝒴, hY, hlim⟩ := common_logFull_scales
    (fun _ => measurable_dilation_mean measurable_absolute_plus)
    (fun _ => dilation_mean_nonneg absolute_plus_nonneg) hsmall
  exact ⟨𝒴, hY, squeeze_zero excess_plus_nonneg excess_plus_le_absolute (hlim 0)⟩

/-- One selection for all `R ≥ 1`, rather than a subsequent intersection
of separate scale sets. The unused index `R=0` is assigned zero error. -/
theorem excess_tau_of_absolute_window (π : LambertDigits.Digits.Laws.MarkDensity)
    (hsmall : LambertDigits.Probability.logScalesPaperSmall
      (fun R => if 1 ≤ R then dilationMean (absoluteTau π R) else fun _ => 0)) :
    LambertDigits.Sieve.Shared.hasVanishingTauExcess π := by
  have hm (R : ℕ) : Measurable
      (if 1 ≤ R then dilationMean (absoluteTau π R) else fun _ => 0) := by
    split_ifs
    · exact measurable_dilation_mean (measurable_absolute_tau π R)
    · exact measurable_const
  have h0 (R : ℕ) (Y : ℝ) :
      0 ≤ (if 1 ≤ R then dilationMean (absoluteTau π R) else fun _ => 0) Y := by
    split_ifs
    · exact dilation_mean_nonneg (absolute_tau_nonneg π R) Y
    · exact le_rfl
  obtain ⟨𝒴, hY, hlim⟩ := common_logFull_scales hm h0 hsmall
  refine ⟨𝒴, hY, fun R hR => ?_⟩
  have hlimR := hlim R
  rw [if_pos hR] at hlimR
  exact squeeze_zero (excess_tau_nonneg π R) (excess_tau_le_absolute π R) hlimR

end LambertDigits.Collision
