import LambertDigits.Correlation.Scale.AbsoluteMean
import LambertDigits.Correlation.Scale.SourceIntervals
import LambertDigits.Correlation.Scale.ScaleChoice
import LambertDigits.Correlation.Scale.TauLowerBound
import LambertDigits.Probability.Coupling.FiniteContracts
import LambertDigits.Probability.Coupling.Budget
import LambertDigits.Probability.Coupling.Projection
import LambertDigits.Arithmetic.Model.MinusCollisionClosure
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Collision
open scoped Classical Topology ENNReal

namespace LambertDigits.Correlation.Scale

private theorem minus_dilatation_eq (Y : ℝ) :
    minusDeviation Y = dilationMean (fun u => LambertDigits.Arithmetic.Model.Cminus u - 1 / 2) Y := by
  unfold minusDeviation
  rw [LambertDigits.Arithmetic.Model.MinusArray.collisionMean_eq]
  simp only [LambertDigits.Arithmetic.Model.PaperParameter.N, dilationMean, sum_sub_distrib, sum_const,
    nsmul_eq_mul, sub_div]
  have hM : 0 < (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card := by
    rw [← LambertDigits.Arithmetic.Model.PaperArray.words_half_eq_full]
    exact LambertDigits.Arithmetic.Model.PaperArray.M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  field_simp [show ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ) ≠ 0 from by exact_mod_cast hM.ne']

private theorem tau_class_dilation_eq (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (Y : ℝ) :
    tauMean R γ Y - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2 =
      dilationMean (fun u => LambertDigits.Sieve.Shared.Ctau R γ u -
        (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2) Y := by
  simp only [tauMean, dilationMean, sum_sub_distrib, sum_const,
    nsmul_eq_mul, sub_div]
  have hM : 0 < (LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card := by
    rw [← LambertDigits.Arithmetic.Model.PaperArray.words_half_eq_full]
    exact LambertDigits.Arithmetic.Model.PaperArray.M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  field_simp [show ((LambertDigits.Arithmetic.Model.PaperArray.fullWords Y).card : ℝ) ≠ 0 from by exact_mod_cast hM.ne']

private theorem minus_local : localBoundedFromOne (fun u => LambertDigits.Arithmetic.Model.Cminus u - 1 / 2) := by
  intro b
  exact ⟨4 * max b 0 + 1 / 2, by positivity, fun u hu => by
    simpa only [absoluteMinus, abs_abs] using absolute_minus_local_bound le_rfl hu⟩

private theorem tau_local (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    localBoundedFromOne (fun u => LambertDigits.Sieve.Shared.Ctau R γ u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2) := by
  intro b
  refine ⟨4 * max b 0 + |(LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2|, by positivity, ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Ctau_nonneg R γ hu0.le)]
  linarith [Ctau_le_four_mul R γ hu0, hu.2.trans (le_max_left b 0)]

private theorem small_dilation_mean_sum {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ)
    (hm : ∀ i, Measurable (F i)) (hloc : ∀ i, localBoundedFromOne (F i))
    (h : ∀ i, smallDilationIntervals (F i)) :
    Measurable (fun u => ∑ i, F i u) ∧ localBoundedFromOne (fun u => ∑ i, F i u) ∧
      smallDilationIntervals (fun u => ∑ i, F i u) := by
  classical
  have hLoc : localBoundedFromOne (fun u => ∑ i, F i u) := by
    intro b
    choose C hC hbound using fun i => hloc i b
    exact ⟨∑ i, C i, sum_nonneg (fun i _ => hC i), fun u hu =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hbound i u hu)⟩
  refine ⟨Finset.measurable_sum _ (fun i _ => hm i), hLoc, ?_⟩
  intro ε hε
  let n : ℝ := Fintype.card ι + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hev : ∀ᶠ X : ℝ in atTop, ∀ i, |∫ u in Set.Icc (X ^ (3 / 5 : ℝ))
      (X ^ (9 / 10 : ℝ)), F i u / u| ≤ (ε / n) * Real.log X :=
    eventually_all.mpr fun i => h i _ (div_pos hε hn)
  filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with X hev hX
  let a := X ^ (3 / 5 : ℝ)
  let b := X ^ (9 / 10 : ℝ)
  have ha := (Real.one_lt_rpow hX (show 0 < (3 / 5 : ℝ) by norm_num)).le
  have hi (i : ι) : IntegrableOn (fun u => F i u / u) (Set.Icc a b) := by
    obtain ⟨C, hC, hb⟩ := hloc i b
    exact weighted_integrable_on_of_local_bound (hm i) ha hC
      (fun u hu => hb _ ⟨ha.trans hu.1, hu.2⟩)
  simp_rw [sum_div]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hev i).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_univ]
  have hcard : (Fintype.card ι : ℝ) ≤ n := by dsimp [n]; linarith
  calc
    _ ≤ n * ((ε / n) * Real.log X) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (div_nonneg hε.le hn.le) (Real.log_pos hX).le)
    _ = _ := by field_simp

theorem collision_from_h_star_and_lower_bound (hH : LambertDigits.Correlation.Logarithmic.hStar) (hTau : tauLowerBound) :
    collisionFromLog := by
  have heqM : minusDeviation = dilationMean (fun u => LambertDigits.Arithmetic.Model.Cminus u - 1 / 2) :=
    funext minus_dilatation_eq
  have hmM : Measurable minusDeviation := by
    rw [heqM]
    exact measurable_dilation_mean (measurable_Cminus.sub measurable_const)
  have hlocM : localBoundedFromOne minusDeviation := by
    rw [heqM]
    exact dilation_mean_local minus_local
  have hsM : smallDilationIntervals minusDeviation := by
    rw [heqM]
    exact small_dilation_intervals
      (measurable_Cminus.sub measurable_const) minus_local (minus_source_intervals hH)
  have hlowM (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℝ in atTop, -ε ≤ minusDeviation Y := by
    obtain ⟨Y₀, _, hy⟩ := LambertDigits.Arithmetic.Model.collision_mean_minus_lower_of_contracts
      LambertDigits.Probability.Coupling.core_collision_contract LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
      LambertDigits.Sieve.model_lemma26 LambertDigits.Arithmetic.Model.divisor_density_lemma_a5 ε hε
    filter_upwards [eventually_ge_atTop Y₀] with Y hY
    unfold minusDeviation
    linarith only [hy Y hY]
  have ht (R : ℕ) (hR : 1 ≤ R) : Measurable (tauDeviation R) ∧
      localBoundedFromOne (tauDeviation R) ∧ smallDilationIntervals (tauDeviation R) := by
    let F (γ : LambertDigits.Digits.Laws.OddResidue R) := fun u =>
      LambertDigits.Sieve.Shared.Ctau R γ u - (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2 / 2
    have heq : tauDeviation R = fun Y => ∑ γ, dilationMean (F γ) Y := by
      funext Y
      unfold tauDeviation tauTarget
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun γ _ => tau_class_dilation_eq R γ Y
    rw [heq]
    exact small_dilation_mean_sum (fun γ => dilationMean (F γ))
      (fun γ => measurable_dilation_mean ((measurable_Ctau R γ).sub measurable_const))
      (fun γ => dilation_mean_local (tau_local R γ))
      (fun γ => small_dilation_intervals ((measurable_Ctau R γ).sub measurable_const)
        (tau_local R γ) (tau_source_intervals hH R hR γ))
  exact collision_from_small_absolute_means hmM (fun R hR => (ht R hR).1)
    (small_abs_mean hmM hlocM hsM hlowM)
    (fun R hR => small_abs_mean (ht R hR).1 (ht R hR).2.1 (ht R hR).2.2 (hTau R hR))

theorem collision_from_h_star (hH : LambertDigits.Correlation.Logarithmic.hStar) : collisionFromLog :=
  collision_from_h_star_and_lower_bound hH tau_lower_bound

#check @collision_from_h_star_and_lower_bound
#check @collision_from_h_star
#print axioms collision_from_h_star_and_lower_bound
#print axioms collision_from_h_star
#print axioms minus_dilatation_eq
#print axioms tau_class_dilation_eq
#print axioms minus_local
#print axioms tau_local
#print axioms small_dilation_mean_sum
end LambertDigits.Correlation.Scale
