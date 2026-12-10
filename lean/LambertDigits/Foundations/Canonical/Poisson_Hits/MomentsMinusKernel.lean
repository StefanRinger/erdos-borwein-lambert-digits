import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsMinus
import LambertDigits.Poisson.Hits.WindowAdapter
import LambertDigits.Poisson.Hits.WindowRates

/-! # Separate core errors of the actual minus array

The existing arithmetic budget and antipinning rates are transported to
`LambertDigits.Probability`. The codegree budget and the conditional square-sum majorant
are controlled separately. The already established divisor density the corresponding statement
is used, rather than introduced as a new assumption.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The reference parameters needed later are eventually valid. -/
theorem minus_reference_parameter_eventually :
    ∀ᶠ Y : ℝ in atTop,
      0 < eta0 Y ∧ eta0 Y ≤ Real.exp (-6) ∧ 0 < Real.log (1 / eta0 Y) := by
  have he := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  filter_upwards [poisson_mean_tendsto.eventually_ge_atTop 2,
    nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower, he]
    with Y hμ hν hlog heY
  exact ⟨eta0_pos (by linarith), heY, by linarith⟩

/-- All hypothetical lists satisfy the original geometry.
Discarded initial classes retain their weights and cells. -/
theorem minus_kernel_geometry_eventually {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    ∀ᶠ Y in l,
      LambertDigits.Probability.Geometry (arithToKernel (F Y)) (I Y (1 / 2)) (codegree Y) (mStar Y)
        (arrayMultiplicity Y (1 / 2) (goodClass Y)) := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hlam hnu
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  apply arith_to_kernel_geometry
  apply LambertDigits.Arithmetic.Model.MinusArray.kernel_field_geometry Y (1 / 2) (by norm_num)
  intro d hd hdD
  exact dvd_Q_of_le_D_sq hlam hnu hd
    (hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
      (by decide : (2 : ℕ) ≠ 0)))

/-- The small reference masses are controlled for all initial classes,
sites and cells; they are not restricted to realized paths. -/
theorem minus_kernel_reference_eventually
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    ∀ᶠ Y in l, (arithToKernel (F Y)).smallReference (eta0 Y) := by
  filter_upwards [hF, (poisson_mean_tendsto.eventually_ge_atTop 2).filter_mono hl]
    with Y hFY hμ
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  intro s i a
  rw [arith_to_kernel_reference_hits]
  exact LambertDigits.Arithmetic.Model.MinusArray.kernel_field_atom hBudget hProjektion
    Y (1 / 2) (goodClass Y) K hμ s i a

/-- One established arithmetic constant controls the budget, the codegree
budget and the antipinning majorant, each uniformly in K. -/
theorem minus_model_error_bounds
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).Kbar /
            J Y (1 / 2) ≤ normBudget C (1 / 2) Y ∧
        (codegree Y : ℝ) *
            (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).Kbar /
            J Y (1 / 2) ≤ normCodegreeBudget C (1 / 2) Y ∧
        (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).s2Star
            (I Y (1 / 2)) (mStar Y) (eta0 Y) / J Y (1 / 2) ≤ normS2 C (1 / 2) Y := by
  obtain ⟨C, hC, hdichte⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨C, hC, ?_⟩
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hratio := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
    eventually_x0_lt_ell, hratio, nu_tendsto.eventually_ge_atTop 16,
    eventually_log_eta0_lower] with Y hdy hD hm hr hν hlog
  intro K
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply hYd Y hdy d hd
    have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    exact hdD.trans hself
  have hI : (I Y (1 / 2) : ℝ) / J Y (1 / 2) ≤ 2 := by
    rw [LambertDigits.Arithmetic.Model.MinusArray.normalization_eq Y (1 / 2)
      (by norm_num) (by norm_num) hm]
    exact hr.le
  have hrho : divisorDensity (D Y) ≤ C * rhoMajorant Y := hdichte (D Y) hD
  have hK := LambertDigits.Arithmetic.Model.MinusArray.kernel_field_norm_budget hBudget hProjektion hC.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    hdQ hm hr.le hrho (goodClass Y) K
  have hcK := LambertDigits.Arithmetic.Model.MinusArray.kernel_field_norm_codegree_budget hC.le
    (by norm_num : (0 : ℝ) < 1 / 2) (goodClass Y) K hK
  have hden : 0 < Real.log (1 / eta0 Y) := by linarith
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
  have hS :
      (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).s2Star
          (I Y (1 / 2)) (mStar Y) (eta0 Y) / J Y (1 / 2) ≤ normS2 C (1 / 2) Y :=
    S2_norm_le (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K)
      (I Y (1 / 2)) (mStar Y)
      (normBudget_nonneg hC.le (by norm_num) Y) hK hfloor hm1 hI hden
  exact ⟨hK, hcK, hS⟩

/-- Small codegree entropy under the unchanged initial weights. -/
theorem minus_kernel_codegree_budget_tendsto
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    Tendsto (fun Y => (codegree Y : ℝ) * (arithToKernel (F Y)).Kbar / J Y (1 / 2))
      l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := minus_model_error_bounds hBudget hProjektion
  apply squeeze_zero' _ _ ((norm_codegree_budget_tendsto C (1 / 2)).mono_left hl)
  · apply Eventually.of_forall
    intro Y
    rw [arith_to_kernel_kbar]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (F Y).Kbar_nonneg)
      (Nat.cast_nonneg _)
  · filter_upwards [hF, hbound.filter_mono hl] with Y hFY hb
    obtain ⟨K, hK⟩ := hFY
    rw [arith_to_kernel_kbar, hK]
    exact (hb K).2.1

/-- The separate antipinning majorant vanishes. This proof uses no
upper collision assumption. -/
theorem minus_kernel_s2_star_tendsto
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    Tendsto (fun Y => (arithToKernel (F Y)).s2Star (I Y (1 / 2)) (mStar Y) (eta0 Y) /
      J Y (1 / 2)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := minus_model_error_bounds hBudget hProjektion
  apply squeeze_zero' _ _ ((normS2_tendsto C (1 / 2)).mono_left hl)
  · filter_upwards [minus_reference_parameter_eventually.filter_mono hl] with Y heta
    rw [arith_to_kernel_s2_star]
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold LambertDigits.Arithmetic.Model.ReadField.s2Star
    have hK := (F Y).Kbar_nonneg
    have hlog := heta.2.2.le
    positivity
  · filter_upwards [hF, hbound.filter_mono hl] with Y hFY hb
    obtain ⟨K, hK⟩ := hFY
    rw [arith_to_kernel_s2_star, hK]
    exact (hb K).2.2

/-- Equation (3.51) in the data type of the established core. -/
theorem minus_kernel_first_moment
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    Tendsto (fun Y =>
      ((arithToKernel (F Y)).Flambda (fun _ _ => 1) -
        (arithToKernel (F Y)).Qlambda (fun _ _ => 1)) / J Y (1 / 2)) l (𝓝 0) := by
  simpa only [arith_to_kernel_flambda, arith_to_kernel_qlambda] using
    minus_weighted_first_moment hl F hF

/-- The one-sided pair hypothesis in the data type of the established core. -/
theorem minus_kernel_positive_pair_error
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((arithToKernel (F Y)).P2 - (arithToKernel (F Y)).Qlambda (fun _ _ => 1)) /
        J Y (1 / 2))) l (𝓝 0) := by
  simpa only [arith_to_kernel_p2, arith_to_kernel_qlambda] using
    minus_positive_pair_error hl F hF hex

/-- The actual half-word windows eventually form an S-W scheme. -/
theorem minus_kernel_window_scheme_eventually {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) (R : ℕ) (hR : 0 < R) :
    ∀ᶠ Y in l, ∃ W : LambertDigits.Probability.WindowScheme (arithToKernel (F Y)) R (1 / 2) R,
      W.window = fun _ => windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R := by
  filter_upwards [hF, (minus_window_width_eventually R).filter_mono hl]
    with Y hFY hbreit
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  refine ⟨minusKernelWindowScheme Y (1 / 2) R hR hbreit (goodClass Y) K, ?_⟩
  rfl

/-- Proposition, through the absolute conditional model-window error.
The S-W core is used directly. Absolute value precedes the mean over initial
classes and windows, and the original scale filter is retained.
-/
theorem minus_window_error_tendsto
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0))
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
    (minus_kernel_positive_pair_error hl F hF hex)
  · exact (minus_cell_incidence_pos.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2.1)
  · exact Eventually.of_forall (fun _ _ _ => by norm_num)
  · exact Eventually.of_forall (fun _ _ _ => le_rfl)

/-- Completed model-window theorem with the family constructed from
Lemma. No further model-realization assumption remains in the theorem statement.
-/
theorem minus_model_window_from_excess
    (h26 : LambertDigits.Arithmetic.Model.modelLemma26)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (minusModelFamily Y))
      (fun _ => windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R)
      (fun _ _ => 1) (theta Y)) l (𝓝 0) :=
  minus_window_error_tendsto hBudget hProjektion hl minusModelFamily
    ((minus_model_family_eventually h26).filter_mono hl) hex R hR theta

#print axioms minus_model_error_bounds
#print axioms minus_kernel_codegree_budget_tendsto
#print axioms minus_kernel_s2_star_tendsto
#print axioms minus_kernel_positive_pair_error
#print axioms minus_window_error_tendsto
#print axioms minus_model_window_from_excess

end LambertDigits.Poisson.Hits
