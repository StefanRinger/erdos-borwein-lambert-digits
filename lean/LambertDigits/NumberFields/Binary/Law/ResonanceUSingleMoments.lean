import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceULimitTargets

/-! # Actual uncapped individual-class moments

The type cut is removed only after the uniform error comparison. The field
family stays the same throughout; in particular, there is no new coupling.
-/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem f_target_upper_eventually (r C R γ P k₀ : ℕ) (hr : 0 < r)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      (field d r C R γ Y η (goodClass C Y) K).fTarget (target d r C R γ P k₀ Y η) /
        LambertDigits.Additive.Model.TameParameters.J C Y η ≤
          d.classSquareMass r R γ P k₀ + 2*classCapError d r R γ P k₀ + ε := by
  have hlim : Tendsto (fun Y => ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) * d.classSquareMass r R γ P k₀) atTop
      (𝓝 (d.classSquareMass r R γ P k₀)) := by
    simpa only [one_mul] using (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).mul_const
      (d.classSquareMass r R γ P k₀)
  have hmass := hlim.eventually (ge_mem_nhds
    (show d.classSquareMass r R γ P k₀ < d.classSquareMass r R γ P k₀ + ε by linarith))
  filter_upwards [hmass,
    LambertDigits.Poisson.Hits.fixedPeriod_dvd_quotient_eventually (d.markPeriod r P k₀) (d.markPeriod_pos r P k₀),
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).eventually
      (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hm hp hx hI hlam hnu
  intro K
  have haQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2:ℕ)≠0)))
  have hlabel := (abs_le.mp (sourceWeightSum_initial_error d r C R γ P k₀ Y η hS haQ
    (fun a ha => hp a (dilations_pos ha) (dilations_le ha)))).2
  change sourceMean d r C R γ P k₀ Y η - _ ≤
    (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)*classCapError d r R γ P k₀ at hlabel
  have hloss := (f_target_loss d r C R γ P k₀ hr Y η K).1
  have hJ : (0:ℝ)<LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hx
  have hh := div_le_div_of_nonneg_right (show
      (field d r C R γ Y η (goodClass C Y) K).fTarget (target d r C R γ P k₀ Y η) ≤
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)*d.classSquareMass r R γ P k₀ +
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)*classCapError d r R γ P k₀ by linarith) hJ.le
  have hc := mul_le_mul_of_nonneg_right hI (classCapError_nonneg d r R γ P k₀)
  have hid (a b z : ℝ) : (a*b+a*z)/(LambertDigits.Additive.Model.TameParameters.J C Y η : ℝ) =
      (a/LambertDigits.Additive.Model.TameParameters.J C Y η)*b +
      (a/LambertDigits.Additive.Model.TameParameters.J C Y η)*z := by ring
  rw [hid] at hh
  linarith

theorem limit_first_moment {r : ℕ} (hr : 0 < r) (C R γ : ℕ)
    (hC : d.C ≤ (C:ℝ)) (htC : 2 * (t * DataSourceModel.bound d) ≤ C) {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2)
    {l : Filter ℝ} (hl : l≤atTop)
    (F : ∀ Y:ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l, ∃ K : ∀ s:Fin (Q Y), DataSourceModel.Coupling d C Y s,
      F Y = field d r C R γ Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).fTarget (limitTarget d r C R γ Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 (2*d.collisionConstant r R γ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/20
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hm := (d.classSquareMass_tendsto r R γ).eventually (Metric.ball_mem_nhds _ hδ)
  have hc := (classCapError_tendsto d r R γ).eventually (ge_mem_nhds hδ)
  have he := (LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul ((t:ℝ)/r)).eventually
    (ge_mem_nhds (by simpa using hδ))
  obtain ⟨P, hP, hmP, hcP, heP⟩ :=
    ((eventually_ge_atTop (d.factors.S₀.sup id)).and (hm.and (hc.and he))).exists
  have hS : ∀ p∈d.factors.S₀,p≤P := fun p hp => (le_sup (f:=id) hp).trans hP
  have hmP' : |d.classSquareMass r R γ P (2*P)-2*d.collisionConstant r R γ|≤δ := by
    exact (show _ < δ by simpa only [Metric.mem_ball, Real.dist_eq] using hmP).le
  have hη1 : η≤1 := by linarith
  filter_upwards [hmodel,
    (f_target_lower_eventually d r C R γ P (2*P) hr hC htC hS η hη hηhalf δ hδ).filter_mono hl,
    (f_target_upper_eventually d r C R γ P (2*P) hr hS η hη hη1 δ hδ).filter_mono hl,
    (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).eventually
      (ge_mem_nhds (by norm_num : (1:ℝ)<2)) |>.filter_mono hl,
    (LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl,
    (D_tendsto.eventually_ge_atTop P).filter_mono hl,
    (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
    (nu_tendsto.eventually_ge_atTop 1).filter_mono hl]
      with Y hmodel hlo hup hI hx hD hlam hnu
  obtain ⟨K, hF⟩ := hmodel
  rw [hF, Real.dist_eq]
  let FF := field d r C R γ Y η (goodClass C Y) K
  have hdQ : ∀ a:ℕ,0<a→a≤D Y→a∣Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha
      (haD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2:ℕ)≠0)))
  have hG := field_geometry d r C R γ hr hC Y η hηhalf
    (fun p hp => (hS p hp).trans hD) hdQ (goodClass C Y) K
  have hcell : 0<cellCount r C Y η := by
    rw [physical_cellCount]
    exact Nat.mul_pos hr (LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hx)
  have hJ : (0:ℝ)<LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hx
  have hp := MomentContinuity.f_target_error FF
    (target d r C R γ P (2*P) Y η) (limitTarget d r C R γ Y η) δ hδ.le
    (fun s a => (target_error d r C R γ P (2*P) Y η hS s a).trans heP) hcell hG
  have hp' := div_le_div_of_nonneg_right hp hJ.le
  have hb : |FF.fTarget (target d r C R γ P (2*P) Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η - FF.fTarget (limitTarget d r C R γ Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η| ≤ 2*δ := by
    rw [← sub_div, abs_div, abs_of_pos hJ]
    exact hp'.trans (by
      calc
        _ = δ * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) := by ring
        _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hI hδ.le
        _ = 2*δ := by ring)
  have hlow := hlo K
  have hupp := hup K
  obtain ⟨ha,hb⟩ := abs_le.mp hb
  obtain ⟨hmlo,hmhi⟩ := abs_le.mp hmP'
  apply abs_lt.mpr
  dsimp only [FF] at ha hb
  dsimp only [δ] at *
  constructor <;> linarith

theorem limit_square_moment {r : ℕ} (hr : 0<r) (C R γ : ℕ) {η:ℝ}
    (hη:0<η) (hη1:η≤1) {l:Filter ℝ} (hl:l≤atTop)
    (F:∀ Y:ℝ,ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hπ:∀ᶠ Y in l,∀ s,(F Y).π s=initialWeight Y s) :
    Tendsto (fun Y => (F Y).qTarget (limitTarget d r C R γ Y η) /
      LambertDigits.Additive.Model.TameParameters.J C Y η) l (𝓝 (2*d.collisionConstant r R γ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _
    ((fixed_boundary_rate_tendsto C ((2*(t:ℝ))*∑ φ ∈range t,(limitRate d r R γ φ)^2)
      hη hη1).mono_left hl)
  filter_upwards [hπ,(LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C).filter_mono hl]
    with Y hπ hx
  have hJ:(0:ℝ)<LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hx
  have hh := div_le_div_of_nonneg_right (limit_q_target_error d hr C R γ Y η hx.le (F Y) hπ) hJ.le
  rw [Real.norm_eq_abs]
  have he (A B:ℝ):A/(LambertDigits.Additive.Model.TameParameters.J C Y η:ℝ)-B=
      (A-(LambertDigits.Additive.Model.TameParameters.J C Y η:ℝ)*B)/LambertDigits.Additive.Model.TameParameters.J C Y η := by field_simp
  rw [he,abs_div,abs_of_pos hJ]
  exact hh

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
