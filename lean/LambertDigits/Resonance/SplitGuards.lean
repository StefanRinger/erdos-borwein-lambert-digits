import LambertDigits.Resonance.SplitWeights
import LambertDigits.Resonance.SplitScales
import LambertDigits.Resonance.CoverageProbabilities

/-! # Endpoint guards and the gap for the two-class row -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {a : Fin 2 → ℕ} (d : MultiValueData a)
  {c r t : ℕ} {D : Parameters} {P : Grid}

theorem means_large {δ : ℝ} (hδ : 0 < δ) (hm : SplitMass d.P₀ (d.P 0) δ) :
    ∀ᶠ Y : ℕ in atTop, 2 ≤ d.classWindowMass Y 0 ∧ 2 ≤ d.classWindowMass Y 1 := by
  filter_upwards [splitMeans d hδ hm,
    ((tendsto_rpow_atTop hδ).comp (lambda_tendsto d.majorantModel)).eventually_ge_atTop 4]
    with Y h₁ h₂
  change 4 ≤ lambda d.majorantModel Y ^ δ at h₂
  exact le_min_iff.mp (le_trans (by linarith : 2 ≤ lambda d.majorantModel Y ^ δ / 2) h₁)

theorem cap_eq {Y : ℕ}
    (h : Fits ((scales d c r t).grid d Y) D (d.classWindowMass Y)
      (MembershipParameters.center d Y)) (hc : D.c = fixedRadiusPoissonConstant 4) :
    (scales d c r t).θ Y = D.cap := by
  simp only [scales, minor, Parameters.cap, Parameters.m, h.left, h.right, hc]

theorem gap_width {Y : ℕ} (hc : 1 < (c : ℝ))
    (h : Fits ((scales d c r t).grid d Y) D (d.classWindowMass Y)
      (MembershipParameters.center d Y)) :
    8 * D.radius ≤ (c : ℝ) ^ (scales d c r t).k Y := by
  have hl : (L0 d.majorantModel Y : ℝ) = D.L := h.width
  have hcp := zero_lt_one.trans hc
  have hlog := (Real.log_pos hc).ne'
  have hL : 0 < D.L := by linarith [D.hL]
  have hm := D.min_pos
  have hsq : sqrt (2 * D.m) ≤ 2 * sqrt D.m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hm.le]
    linarith
  have hM : minor d Y = D.m := by rw [minor, h.left, h.right]; rfl
  dsimp only [scales]
  rw [hM, hl, Real.rpow_def_of_pos hcp, mul_div_cancel₀ _ hlog, Real.exp_log (by positivity)]
  unfold Parameters.radius
  linarith [mul_le_mul_of_nonneg_left hsq hL.le]

theorem guard_bounds {L : ℕ} {γ : ℝ} (h : P.Valid) (hc : 2 ≤ (c : ℝ))
    (hγ : 1 ≤ |γ|) (hγ' : |γ| < (c : ℝ) ^ (P.H : ℝ))
    (hsep : 8 * D.radius ≤ (c : ℝ) ^ P.k) (hk : P.k ≤ P.H)
    (hL : 1 ≤ L) (hB : 2 ≤ c ^ P.r) :
    Geometry P D c (c ^ P.r) L γ := by
  have hc' : 1 < (c : ℝ) := by linarith
  have hc₀ := zero_lt_one.trans hc'
  have hH : (1 : ℝ) ≤ P.H := by exact_mod_cast h.hH
  refine ⟨h, hc', rfl, abs_pos.mp (by linarith), hsep, ?_, ?_⟩
  · calc
      (4 : ℝ) ≤ (c : ℝ) ^ (2 : ℕ) := by nlinarith
      _ = (c : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (c : ℝ) ^ (2 * P.guard) :=
        Real.rpow_le_rpow_of_exponent_le hc'.le (by push_cast; linarith [h.hHG])
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hc₀.le _) hγ
  · have hp : (2 : ℝ) ≤ ((c ^ P.r : ℕ) : ℝ) ^ L := by
      have hb : (2 : ℝ) ≤ ((c ^ P.r : ℕ) : ℝ) := by exact_mod_cast hB
      exact hb.trans (le_self_pow₀ (by linarith) (by omega))
    have hhalf : 1 / ((c ^ P.r : ℕ) : ℝ) ^ L ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hp
    have hr : 0 < D.radius := by linarith [D.radius_ge]
    have bound : 8 * D.radius * scale c γ (-P.guard) < 1 := by
      unfold scale
      calc
        _ < 8 * D.radius * ((c : ℝ) ^ (P.H : ℝ) * (c : ℝ) ^ (-P.guard)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hγ'
            (Real.rpow_pos_of_pos hc₀ _)) (by positivity)
        _ ≤ (c : ℝ) ^ P.k * ((c : ℝ) ^ (P.H : ℝ) * (c : ℝ) ^ (-P.guard)) :=
          mul_le_mul_of_nonneg_right hsep (by positivity)
        _ ≤ 1 := by
          rw [← Real.rpow_add hc₀, ← Real.rpow_add hc₀]
          exact Real.rpow_le_one_of_one_le_of_nonpos hc'.le (by linarith [h.hHG])
    linarith

theorem eventually_geometry (h : (scales d c r t).Valid d) :
    ∀ᶠ Y : ℕ in atTop, ∀ D : Parameters,
      Fits ((scales d c r t).grid d Y) D (d.classWindowMass Y)
        (MembershipParameters.center d Y) →
      Geometry ((scales d c r t).grid d Y) D c (c ^ r) (d.wordLengthNat Y) (d.coeff 1) := by
  let S := scales d c r t
  have hc : (2 : ℝ) ≤ c := by exact_mod_cast (show 2 ≤ c from h.hc)
  have hc' : 1 < (c : ℝ) := by linarith
  have hv : ∀ᶠ Y in atTop, |(d.coeff 1 : ℝ)| < (c : ℝ) ^ S.H d Y :=
    ((tendsto_pow_atTop_atTop_of_one_lt hc').comp h.H_tendsto).eventually_gt_atTop _
  have hg : (1 : ℝ) ≤ |(d.coeff 1 : ℝ)| := by exact_mod_cast Int.one_le_abs d.coeff_one_ne_zero
  filter_upwards [h.step_div_H.eventually_le_const zero_lt_one, hv,
    d.wordLengthNat_tendsto.eventually_ge_atTop 1] with Y hstep hγ hL
  intro D hf
  have hH : (0 : ℝ) < S.H d Y := Nat.cast_pos.mpr hf.valid.hH
  have hk : S.k Y ≤ (S.H d Y : ℝ) :=
    (le_add_of_nonneg_right (S.grid d Y).width_nonneg).trans ((div_le_one hH).mp hstep)
  exact guard_bounds hf.valid hc hg (by rw [Real.rpow_natCast]; exact hγ)
    (gap_width d hc' hf) hk hL h.base

end LambertDigits.Resonance.Lattice.SplitPoisson
