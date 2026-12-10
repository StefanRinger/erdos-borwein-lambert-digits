import LambertDigits.Certificates.PureExcessDirectMarks
import LambertDigits.Foundations.Canonical.Binary.ProxyKernelParameter

/-!
# Existing entropy and reference bounds on physical marked cells

The original source distributions and read budgets are unchanged. The
normalizing cell count is r times the original count; all nonnegative bounds
therefore follow from the established original-scale estimates.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Certificates.PureDirectKernel
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
  LambertDigits.Binary LambertDigits.Binary.ProxyModel LambertDigits.Binary.ProxyKernelParameter PureDirectModel

abbrev directField (r : ℕ) (Y : ℝ) (G : ℕ) :=
  ReadField (Fin (Q Y)) (cellCount r Y (1 / 2) * G) (k Y)

abbrev DirectLabels (r : ℕ) (Y : ℝ) (G : ℕ) :=
  Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y (1 / 2)) → Fin G

theorem incidence_cell_ratio (r G : ℕ) :
    Tendsto (fun Y => (I Y (1/2) : ℝ)/(cellCount r Y (1/2)*G : ℕ))
      atTop (𝓝 (1/(r*G : ℕ))) := by
  simpa only [cellCount_eq,Nat.mul_left_comm,Nat.mul_assoc,Nat.cast_mul]
    using proxy_incidence_cell_ratio (r*G)

theorem proxy_kernel_geometry_eventually {r τ G : ℕ} (hr : 0 < r) (hτ : 0 < τ)
    (label : ∀ Y, DirectLabels r Y G) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, directField r Y G)
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) (label Y) K) :
    ∀ᶠ Y in l,
      LambertDigits.Probability.Geometry (arithToKernel (F Y)) (I Y (1 / 2))
        (scaledCodegree τ Y) (mStar Y) (arrayMultiplicity Y (1 / 2) (goodClass Y)) := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hlam hnu
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  apply arith_to_kernel_geometry
  apply PureDirectMarked.coupledField_geometry r hτ hr Y (1 / 2) (by norm_num)
  intro d hd hdD
  exact dvd_Q_of_le_D_sq hlam hnu hd
    (hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
      (by decide : (2 : ℕ) ≠ 0)))

theorem proxy_kernel_reference_eventually {r τ G : ℕ} (hr : 0 < r) (hτ : 0 < τ)
    (label : ∀ Y, DirectLabels r Y G) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, directField r Y G)
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) (label Y) K) :
    ∀ᶠ Y in l, (arithToKernel (F Y)).smallReference (eta0 Y) := by
  filter_upwards [hF, (poisson_mean_tendsto.eventually_ge_atTop 2).filter_mono hl]
    with Y hFY hμ
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  intro s i a
  rw [arith_to_kernel_reference_hits]
  exact PureDirectMarked.coupledField_atom r hτ Y (1 / 2) (goodClass Y) (label Y) K hμ s i a

/-- The concrete entropy bound, first normalised by the original height cells. -/
theorem coupledField_normBudget_basis {r τ G : ℕ} (hr : 0 < r) (hτ : 0 < τ)
    {C Y η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (hm : x0 Y < ell Y) (hRatio : (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) ≤ 2)
    (hdichte : divisorDensity (D Y) ≤ C * rhoMajorant Y)
    (good : Fin (Q Y) → Prop)
    (label : Fin (Q Y) → Fin (k Y) → Fin (cellCount r Y η) → Fin G)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (PureDirectMarked.coupledField r hτ Y η good label K).Kbar / J Y η ≤ normBudget C η Y := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < J Y η := by exact_mod_cast J_pos Y hη hη1 hm
  have hk := candidates_div_j_le Y η hη hη1 hm hRatio
  have hb := PureDirectMarked.coupledField_budget_density r hτ Y η hηhalf hdQ good label K
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdichte (by positivity : 0 ≤ 2 * (k Y : ℝ))) (log_w_nonneg Y)
  have hh : (PureDirectMarked.coupledField r hτ Y η good label K).Kbar ≤
      2 * (k Y : ℝ) * (C * rhoMajorant Y) * Real.log (w Y + 1) := hb.trans hstep
  have hnorm := div_le_div_of_nonneg_right hh hJ.le
  have hcoef : 0 ≤ 2 * C * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  have hlast := mul_le_mul_of_nonneg_right hk hcoef
  calc
    _ ≤ (2 * (k Y : ℝ) * (C * rhoMajorant Y) * Real.log (w Y + 1)) / J Y η := hnorm
    _ = ((k Y : ℝ) / J Y η) * (2 * C * rhoMajorant Y * Real.log (w Y + 1)) := by ring
    _ ≤ (6 / η) * (2 * C * rhoMajorant Y * Real.log (w Y + 1)) := hlast
    _ = normBudget C η Y := by unfold normBudget; ring

theorem div_physical_marks_le_basis {x : ℝ} (hx : 0 ≤ x)
    {r : ℕ} (hr : 0 < r) (G : ℕ) (hG : 0 < G) (Y η : ℝ) :
    x/(cellCount r Y η*G : ℕ) ≤ x/J Y η := by
  simpa only [cellCount_eq,Nat.mul_left_comm,Nat.mul_assoc] using
    div_finite_marks_le_basis hx (J Y η) (r*G) (Nat.mul_pos hr hG)

/-- Uniform bounds for every actual coupling and every finite labelling. -/
theorem proxy_model_error_bounds {r τ G : ℕ} (hr : 0 < r) (hτ : 0 < τ) (hG : 0 < G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ label : DirectLabels r Y G, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K).Kbar /
            (cellCount r Y (1 / 2) * G : ℕ) ≤ normBudget C (1 / 2) Y ∧
        (scaledCodegree τ Y : ℝ) *
            (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K).Kbar /
            (cellCount r Y (1 / 2) * G : ℕ) ≤ (τ : ℝ) * normCodegreeBudget C (1 / 2) Y ∧
        (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K).s2Star
            (I Y (1 / 2)) (mStar Y) (eta0 Y) /
            (cellCount r Y (1 / 2) * G : ℕ) ≤ normS2 C (1 / 2) Y := by
  obtain ⟨C, hC, hdichte⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  refine ⟨C, hC, ?_⟩
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hratio := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
    eventually_x0_lt_ell, hratio, nu_tendsto.eventually_ge_atTop 16,
    eventually_log_eta0_lower] with Y hdy hD hm hRatio hν hlog
  intro label K
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply hYd Y hdy d hd
    have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    exact hdD.trans hself
  have hIbase : (I Y (1 / 2) : ℝ) / J Y (1 / 2) ≤ 2 := by
    rw [LambertDigits.Arithmetic.Model.MinusArray.normalization_eq Y (1 / 2)
      (by norm_num) (by norm_num) hm]
    exact hRatio.le
  have hI : (I Y (1 / 2) : ℝ) / (cellCount r Y (1 / 2) * G : ℕ) ≤ 2 :=
    (div_physical_marks_le_basis (Nat.cast_nonneg _) hr G hG Y (1/2)).trans hIbase
  have hrho : divisorDensity (D Y) ≤ C * rhoMajorant Y := hdichte (D Y) hD
  have hKbase := coupledField_normBudget_basis hr hτ hC.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    hdQ hm hRatio.le hrho (goodClass Y) label K
  have hK : (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K).Kbar /
      (cellCount r Y (1 / 2) * G : ℕ) ≤ normBudget C (1 / 2) Y :=
    (div_physical_marks_le_basis
      (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K).Kbar_nonneg hr G hG Y (1/2)).trans hKbase
  have hkn := div_nonneg
    (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K).Kbar_nonneg
    (Nat.cast_nonneg (cellCount r Y (1 / 2) * G) : (0 : ℝ) ≤ _)
  have hcscale : (scaledCodegree τ Y : ℝ) ≤ (τ : ℝ) * codegree Y := by
    exact_mod_cast scaled_codegree_le_mul_codegree hτ Y
  have hcpaper := hcscale.trans
    (mul_le_mul_of_nonneg_left (codegree_le_paper Y) (Nat.cast_nonneg τ))
  have hcK := mul_le_mul hcpaper hK hkn
    (by unfold B1; positivity : 0 ≤ (τ : ℝ) * (2 * B1 Y + 1))
  have hden : 0 < Real.log (1 / eta0 Y) := by linarith
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
  have hS := S2_norm_le (PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) label K)
      (I Y (1 / 2)) (mStar Y)
      (normBudget_nonneg hC.le (by norm_num) Y) hK hfloor hm1 hI hden
  exact ⟨hK, by simpa only [normCodegreeBudget, mul_div_assoc, mul_assoc] using hcK, hS⟩

theorem proxy_kernel_codegree_budget_tendsto {r τ G : ℕ} (hr : 0 < r) (hτ : 0 < τ) (hG : 0 < G)
    (label : ∀ Y, DirectLabels r Y G) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, directField r Y G)
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) (label Y) K) :
    Tendsto (fun Y => (scaledCodegree τ Y : ℝ) * (arithToKernel (F Y)).Kbar /
      (cellCount r Y (1 / 2) * G : ℕ)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := proxy_model_error_bounds hr hτ hG
  have hmajor : Tendsto (fun Y => (τ : ℝ) * normCodegreeBudget C (1 / 2) Y) l (𝓝 0) := by
    simpa only [mul_zero] using
      ((norm_codegree_budget_tendsto C (1 / 2)).mono_left hl).const_mul (τ : ℝ)
  apply squeeze_zero' _ _ hmajor
  · apply Eventually.of_forall
    intro Y
    rw [arith_to_kernel_kbar]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (F Y).Kbar_nonneg)
      (Nat.cast_nonneg _)
  · filter_upwards [hF, hbound.filter_mono hl] with Y hFY hb
    obtain ⟨K, hK⟩ := hFY
    rw [arith_to_kernel_kbar, hK]
    exact (hb (label Y) K).2.1

theorem proxy_kernel_s2_star_tendsto {r τ G : ℕ} (hr : 0 < r) (hτ : 0 < τ) (hG : 0 < G)
    (label : ∀ Y, DirectLabels r Y G) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, directField r Y G)
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      F Y = PureDirectMarked.coupledField r hτ Y (1 / 2) (goodClass Y) (label Y) K) :
    Tendsto (fun Y => (arithToKernel (F Y)).s2Star (I Y (1 / 2)) (mStar Y) (eta0 Y) /
      (cellCount r Y (1 / 2) * G : ℕ)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := proxy_model_error_bounds hr hτ hG
  apply squeeze_zero' _ _ ((normS2_tendsto C (1 / 2)).mono_left hl)
  · filter_upwards [minus_reference_parameter_eventually.filter_mono hl] with Y heta
    rw [arith_to_kernel_s2_star]
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold ReadField.s2Star
    have hK := (F Y).Kbar_nonneg
    have hlog := heta.2.2.le
    positivity
  · filter_upwards [hF, hbound.filter_mono hl] with Y hFY hb
    obtain ⟨K, hK⟩ := hFY
    rw [arith_to_kernel_s2_star, hK]
    exact (hb (label Y) K).2.2

#print axioms proxy_kernel_geometry_eventually
#print axioms proxy_kernel_reference_eventually
#print axioms proxy_model_error_bounds
#print axioms proxy_kernel_codegree_budget_tendsto
#print axioms proxy_kernel_s2_star_tendsto

end LambertDigits.Certificates.PureDirectKernel
