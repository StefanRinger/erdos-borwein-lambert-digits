import LambertDigits.Foundations.Canonical.Poisson_Hits.MomentsMinusKernel
import LambertDigits.Poisson.Hits.MarksWindow
import LambertDigits.Poisson.Hits.MarksTargets

/-!
# The marked window core and its arithmetic error rates

There are J·G cells, each window has R·G coordinates, and I/(J·G) converges
to 1/G. The original I source incidences and all initial-class weights
are retained. The target values used here are the densities already
prescribed by the mark.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

abbrev tauField (Y : ℝ) (R : ℕ) :=
  LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y (1 / 2) * TauArray.G R) (k Y)

/-- Exact identification with the marked model field. -/
def isTauModel (Y : ℝ) (R : ℕ) (hR : 1 ≤ R) (F : tauField Y R) : Prop :=
  ∃ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
    F = TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K

/-- Totalization before Lemma becomes valid, retaining all original
weights and every marked cell.
-/
def tauZeroField (Y : ℝ) (R : ℕ) : tauField Y R where
  π := initialWeight Y
  admissible := fun _ _ => {∅}
  P := fun _ x => if x = (fun _ => ∅) then 1 else 0
  q := fun _ _ z => if z = ∅ then 1 else 0
  π_nonneg := initial_weight_nonneg Y
  π_sum := initial_weight_sum Y
  P_nonneg := by intro s x; split_ifs <;> norm_num
  P_sum := by intro s; simp
  pAdmissible := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx
  q_nonneg := by intro s i z; split_ifs <;> norm_num
  q_sum := by intro s i; simp
  qAdmissible := by
    intro s i z hz
    simp only [mem_singleton] at hz
    simp [hz]
  P_ll_q := by
    intro s x hx i
    by_cases h : x = (fun _ => ∅)
    · rw [h]; simp
    · simp [h] at hx

def tauModelFamily (Y : ℝ) (R : ℕ) (hR : 1 ≤ R) : tauField Y R :=
  if h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) then
    TauArray.kernelField Y (1 / 2) R hR (goodClass Y) (Classical.choice h)
  else tauZeroField Y R

theorem tau_model_family_eventually (h26 : modelLemma26) (R : ℕ) (hR : 1 ≤ R) :
    ∀ᶠ Y : ℝ in atTop, isTauModel Y R hR (tauModelFamily Y R hR) := by
  obtain ⟨Y0, _, hY0⟩ := h26
  filter_upwards [eventually_ge_atTop Y0] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ModelCoupling Y s) :=
    ⟨fun s => Classical.choice (hY0 Y hY s)⟩
  refine ⟨Classical.choice h, ?_⟩
  simp only [tauModelFamily, dif_pos h]

/-- Refining the cells divides the normalized incidence count by G. -/
theorem tau_incidence_cell_ratio (R : ℕ) :
    Tendsto (fun Y => (I Y (1 / 2) : ℝ) /
      (J Y (1 / 2) * TauArray.G R : ℕ)) atTop (𝓝 (1 / TauArray.G R)) := by
  simpa only [Nat.cast_mul, div_div] using
    minus_incidence_cell_ratio.div_const (TauArray.G R : ℝ)

/-- Geometry of all hypothetical marked lists. -/
theorem tau_kernel_geometry_eventually (R : ℕ) (hR : 1 ≤ R)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y, tauField Y R)
    (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    ∀ᶠ Y in l,
      LambertDigits.Probability.Geometry (arithToKernel (F Y)) (I Y (1 / 2)) (codegree Y) (mStar Y)
        (arrayMultiplicity Y (1 / 2) (goodClass Y)) := by
  filter_upwards [hF, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hlam hnu
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  apply arith_to_kernel_geometry
  apply TauArray.kernel_field_geometry Y (1 / 2) R hR (by norm_num)
  intro d hd hdD
  exact dvd_Q_of_le_D_sq hlam hnu hd
    (hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
      (by decide : (2 : ℕ) ≠ 0)))

theorem tau_kernel_reference_eventually
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    ∀ᶠ Y in l, (arithToKernel (F Y)).smallReference (eta0 Y) := by
  filter_upwards [hF, (poisson_mean_tendsto.eventually_ge_atTop 2).filter_mono hl]
    with Y hFY hμ
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  intro s i a
  rw [arith_to_kernel_reference_hits]
  exact TauArray.kernel_field_atom hBudget hProjektion
    Y (1 / 2) R hR (goodClass Y) K hμ s i a

/-- The unchanged budget, initially normalized by the original number of
height cells. Source compression does not depend on the number of marks. -/
theorem tau_kernel_field_norm_budget_basis
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {C Y η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (R : ℕ) (hR : 1 ≤ R)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (hm : x0 Y < ell Y) (hr : (LPrime Y : ℝ) / (ell Y - x0 Y : ℕ) ≤ 2)
    (hdichte : divisorDensity (D Y) ≤ C * rhoMajorant Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (TauArray.kernelField Y η R hR gut K).Kbar / J Y η ≤ normBudget C η Y := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < J Y η := by exact_mod_cast J_pos Y hη hη1 hm
  have hk := candidates_div_j_le Y η hη hη1 hm hr
  have hb := TauArray.kernel_field_budget_density hBudget hProjektion Y η R hR hηhalf hdQ gut K
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdichte (by positivity : 0 ≤ 2 * (k Y : ℝ))) (log_w_nonneg Y)
  have hh : (TauArray.kernelField Y η R hR gut K).Kbar ≤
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

/-- Refining the cells does not increase any nonnegative normalized quantity. -/
theorem div_mark_cells_le_basis {x : ℝ} (hx : 0 ≤ x) (J R : ℕ)
    (hR : 1 ≤ R) : x / (J * TauArray.G R : ℕ) ≤ x / J := by
  rw [Nat.cast_mul, ← div_div]
  apply div_le_self (div_nonneg hx (Nat.cast_nonneg _))
  exact_mod_cast Nat.succ_le_of_lt (TauArray.G_pos R hR)

/-- Joint concrete error rates of the marked field. -/
theorem tau_model_error_bounds
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).Kbar /
            (J Y (1 / 2) * TauArray.G R : ℕ) ≤ normBudget C (1 / 2) Y ∧
        (codegree Y : ℝ) * (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).Kbar /
            (J Y (1 / 2) * TauArray.G R : ℕ) ≤ normCodegreeBudget C (1 / 2) Y ∧
        (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).s2Star
            (I Y (1 / 2)) (mStar Y) (eta0 Y) /
            (J Y (1 / 2) * TauArray.G R : ℕ) ≤ normS2 C (1 / 2) Y := by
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
  have hIbase : (I Y (1 / 2) : ℝ) / J Y (1 / 2) ≤ 2 := by
    rw [LambertDigits.Arithmetic.Model.MinusArray.normalization_eq Y (1 / 2)
      (by norm_num) (by norm_num) hm]
    exact hr.le
  have hI : (I Y (1 / 2) : ℝ) / (J Y (1 / 2) * TauArray.G R : ℕ) ≤ 2 :=
    (div_mark_cells_le_basis (Nat.cast_nonneg _) _ R hR).trans hIbase
  have hrho : divisorDensity (D Y) ≤ C * rhoMajorant Y := hdichte (D Y) hD
  have hKbase := tau_kernel_field_norm_budget_basis hBudget hProjektion hC.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    R hR hdQ hm hr.le hrho (goodClass Y) K
  have hK : (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).Kbar /
      (J Y (1 / 2) * TauArray.G R : ℕ) ≤ normBudget C (1 / 2) Y :=
    (div_mark_cells_le_basis (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).Kbar_nonneg
      _ R hR).trans hKbase
  have hkn := div_nonneg
    (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K).Kbar_nonneg
    (Nat.cast_nonneg (J Y (1 / 2) * TauArray.G R) : (0 : ℝ) ≤ _)
  have hcK := mul_le_mul (codegree_le_paper Y) hK hkn (by unfold B1; positivity)
  have hden : 0 < Real.log (1 / eta0 Y) := by linarith
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
  have hS := S2_norm_le (TauArray.kernelField Y (1 / 2) R hR (goodClass Y) K)
      (I Y (1 / 2)) (mStar Y)
      (normBudget_nonneg hC.le (by norm_num) Y) hK hfloor hm1 hI hden
  exact ⟨hK, by simpa only [normCodegreeBudget, mul_div_assoc] using hcK, hS⟩

/-- The codegree-entropy error vanishes with all marks included. -/
theorem tau_kernel_codegree_budget_tendsto
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    Tendsto (fun Y => (codegree Y : ℝ) * (arithToKernel (F Y)).Kbar /
      (J Y (1 / 2) * TauArray.G R : ℕ)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := tau_model_error_bounds hBudget hProjektion R hR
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

/-- The marked antipinning majorant needs no pair upper bound. -/
theorem tau_kernel_s2_star_tendsto
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    Tendsto (fun Y => (arithToKernel (F Y)).s2Star (I Y (1 / 2)) (mStar Y) (eta0 Y) /
      (J Y (1 / 2) * TauArray.G R : ℕ)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := tau_model_error_bounds hBudget hProjektion R hR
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

/-- The same family of all height windows, refined by all marks. -/
def tauWindowFamily (Y : ℝ) (R : ℕ) :
    Finset (Fin (R * TauArray.G R) → Fin (J Y (1 / 2) * TauArray.G R)) :=
  (windowFamily (words Y (1 / 2)) (x0 Y) (ell Y) R).image windowWithMarks

theorem tau_kernel_window_scheme_eventually
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y)) :
    ∀ᶠ Y in l, ∃ W : LambertDigits.Probability.WindowScheme (arithToKernel (F Y))
      (R * TauArray.G R) ((1 / 2 : ℝ) / TauArray.G R) R,
      W.window = fun _ => tauWindowFamily Y R := by
  filter_upwards [hF, (minus_window_width_eventually R).filter_mono hl]
    with Y hFY hbreit
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  refine ⟨TauArray.kernelWindowScheme Y (1 / 2) R hR hbreit (goodClass Y) K, ?_⟩
  rfl

/-- Direct marked S-W conclusion from the two actual moments.
The individual marked cells carry the prescribed intensity πγ;
the family includes all marks together in every window. -/
theorem tau_window_error_tendsto_moments
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (hfirst : Tendsto (fun Y =>
      ((F Y).fTarget (fun _ => TauArray.target π R) -
        (F Y).qTarget (fun _ => TauArray.target π R)) /
          (J Y (1 / 2) * TauArray.G R : ℕ)) l (𝓝 0))
    (hpair : Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ => TauArray.target π R)) /
          (J Y (1 / 2) * TauArray.G R : ℕ))) l (𝓝 0))
    (theta : ℝ → Fin (R * TauArray.G R) → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => tauWindowFamily Y R) (fun _ => TauArray.target π R) (theta Y)) l (𝓝 0) := by
  have hGp := TauArray.G_pos R hR
  have hGr : (0 : ℝ) < TauArray.G R := by exact_mod_cast hGp
  refine window_error_tendsto_moments l
    (I := fun Y => I Y (1 / 2)) (c := codegree) (mStar := mStar)
    (fun Y => arithToKernel (F Y))
    (fun Y => arrayMultiplicity Y (1 / 2) (goodClass Y))
    1 R ((1 / 2 : ℝ) / TauArray.G R) (1 / TauArray.G R)
    (Nat.mul_pos hR hGp) (by norm_num) (by exact_mod_cast hR) (by positivity)
    (fun Y _ => tauWindowFamily Y R) (fun _ _ => TauArray.target π R) eta0 theta
    (tau_kernel_geometry_eventually R hR hl F hF) ?_ ?_ ?_
    (tau_kernel_reference_eventually hBudget hProjektion R hR hl F hF)
    (tau_kernel_window_scheme_eventually R hR hl F hF) ?_ ?_
    ((tau_incidence_cell_ratio R).mono_left hl)
    (tau_kernel_codegree_budget_tendsto hBudget hProjektion R hR hl F hF)
    (tau_kernel_s2_star_tendsto hBudget hProjektion R hR hl F hF) ?_ ?_
  · exact (minus_cell_incidence_pos.filter_mono hl).mono
      (fun _ h => Nat.mul_pos h.1 hGp)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (minus_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2.1)
  · exact Eventually.of_forall (fun _ _ a => TauArray.target_nonneg hπ R hR a)
  · exact Eventually.of_forall (fun _ _ a => TauArray.target_le_one hπ R hR a)
  · simpa only [arith_to_kernel_flambda, arith_to_kernel_qlambda] using hfirst
  · simpa only [arith_to_kernel_p2, arith_to_kernel_qlambda] using hpair

#print axioms tau_model_family_eventually
#print axioms tau_model_error_bounds
#print axioms tau_window_error_tendsto_moments

end LambertDigits.Poisson.Hits
