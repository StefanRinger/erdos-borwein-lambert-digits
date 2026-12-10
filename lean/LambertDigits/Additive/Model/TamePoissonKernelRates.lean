import LambertDigits.Additive.Model.TamePoissonFamily
import LambertDigits.Additive.Model.TameModelEmptyTheorem

/-!
# Geometry, small atoms, and kernel rates of the actual f-family

The target-weighted moments are connected separately. Here the already
established C-budgets are transported to the existing kernel data type
for each actual model choice. The scalar rates are the unchanged
established normalizations of the existing development.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem kernel_geometry_eventually {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    ∀ᶠ Y in l,
      LambertDigits.Probability.Geometry (arithToKernel (F Y)) (TameParameters.I C Y (1 / 2))
        (codegree C Y) (mStar Y) (arrayMultiplicity C Y (1 / 2) (goodClass C Y)) := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hlam hnu
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  apply arith_to_kernel_geometry
  apply model_field_geometry hf C hC Y (1 / 2) (by norm_num)
  intro d hd hdD
  exact dvd_Q_of_le_D_sq hlam hnu hd
    (hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
      (by decide : (2 : ℕ) ≠ 0)))

theorem kernel_reference_eventually (f : ℕ → ℕ) (C : ℕ)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    ∀ᶠ Y in l, (arithToKernel (F Y)).smallReference (eta0 Y) := by
  filter_upwards [hF, (poisson_mean_tendsto.eventually_ge_atTop 2).filter_mono hl]
    with Y hFY hμ
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  intro s i a
  rw [arith_to_kernel_reference_hits]
  exact model_field_atom f C Y (1 / 2) (goodClass C Y) K hμ s i a

theorem model_error_bounds (f : ℕ → ℕ) (C : ℕ) (hC1 : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        (modelField f C Y (1 / 2) (goodClass C Y) K).Kbar /
            TameParameters.J C Y (1 / 2) ≤ normBudget A (1 / 2) Y ∧
        (codegree C Y : ℝ) * (modelField f C Y (1 / 2) (goodClass C Y) K).Kbar /
            TameParameters.J C Y (1 / 2) ≤ normCodegreeBudget ((C : ℝ) * A) (1 / 2) Y ∧
        (modelField f C Y (1 / 2) (goodClass C Y) K).s2Star
            (TameParameters.I C Y (1 / 2)) (mStar Y) (eta0 Y) /
            TameParameters.J C Y (1 / 2) ≤ normS2 A (1 / 2) Y := by
  obtain ⟨A, hA, hdichte⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨A, hA, ?_⟩
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hratio := (tendsto_order.mp (TameParameters.normalization_tendsto C)).2 2 (by norm_num)
  filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
    TameParameters.eventually_x0_lt_ell C, hratio,
    nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
    with Y hdy hD hm hr hν hlog
  intro K
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply hYd Y hdy d hd
    have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    exact hdD.trans hself
  have hI : (TameParameters.I C Y (1 / 2) : ℝ) / TameParameters.J C Y (1 / 2) ≤ 2 := by
    rw [TameParameters.normalization_eq C Y (1 / 2) (by norm_num) (by norm_num) hm]
    exact hr.le
  have hrho : divisorDensity (D Y) ≤ A * rhoMajorant Y := hdichte (D Y) hD
  have hK := model_field_norm_budget f C hA.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    hdQ hm hr.le hrho (goodClass C Y) K
  have hcK := model_field_norm_codegree_budget f C hC1 hA.le
    (by norm_num : (0 : ℝ) < 1 / 2) (goodClass C Y) K hK
  have hden : 0 < Real.log (1 / eta0 Y) := by linarith
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
  have hS : (modelField f C Y (1 / 2) (goodClass C Y) K).s2Star
      (TameParameters.I C Y (1 / 2)) (mStar Y) (eta0 Y) /
      TameParameters.J C Y (1 / 2) ≤ normS2 A (1 / 2) Y :=
    S2_norm_le (modelField f C Y (1 / 2) (goodClass C Y) K)
      (TameParameters.I C Y (1 / 2)) (mStar Y)
      (normBudget_nonneg hA.le (by norm_num) Y) hK hfloor hm1 hI hden
  exact ⟨hK, hcK, hS⟩

theorem kernel_codegree_budget_tendsto (f : ℕ → ℕ) (C : ℕ) (hC1 : 1 ≤ C)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    Tendsto (fun Y => (codegree C Y : ℝ) * (arithToKernel (F Y)).Kbar /
      TameParameters.J C Y (1 / 2)) l (𝓝 0) := by
  obtain ⟨A, _hA, hbound⟩ := model_error_bounds f C hC1
  apply squeeze_zero' _ _ ((norm_codegree_budget_tendsto ((C : ℝ) * A) (1 / 2)).mono_left hl)
  · apply Eventually.of_forall
    intro Y
    rw [arith_to_kernel_kbar]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (F Y).Kbar_nonneg)
      (Nat.cast_nonneg _)
  · filter_upwards [hF, hbound.filter_mono hl] with Y hFY hb
    obtain ⟨K, hK⟩ := hFY
    rw [arith_to_kernel_kbar, hK]
    exact (hb K).2.1

theorem kernel_s2_star_tendsto (f : ℕ → ℕ) (C : ℕ) (hC1 : 1 ≤ C)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    Tendsto (fun Y => (arithToKernel (F Y)).s2Star
      (TameParameters.I C Y (1 / 2)) (mStar Y) (eta0 Y) /
      TameParameters.J C Y (1 / 2)) l (𝓝 0) := by
  obtain ⟨A, _hA, hbound⟩ := model_error_bounds f C hC1
  apply squeeze_zero' _ _ ((normS2_tendsto A (1 / 2)).mono_left hl)
  · filter_upwards [eventually_log_eta0_lower.filter_mono hl,
      (nu_tendsto.eventually_ge_atTop 16).filter_mono hl] with Y hlogLower hnu
    rw [arith_to_kernel_s2_star]
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold LambertDigits.Arithmetic.Model.ReadField.s2Star
    have hK := (F Y).Kbar_nonneg
    have hlog : 0 ≤ Real.log (1 / eta0 Y) := by linarith
    positivity
  · filter_upwards [hF, hbound.filter_mono hl] with Y hFY hb
    obtain ⟨K, hK⟩ := hFY
    rw [arith_to_kernel_s2_star, hK]
    exact (hb K).2.2

#print axioms kernel_geometry_eventually
#print axioms kernel_reference_eventually
#print axioms model_error_bounds
#print axioms kernel_codegree_budget_tendsto
#print axioms kernel_s2_star_tendsto

end LambertDigits.Additive.Model.TameModel
