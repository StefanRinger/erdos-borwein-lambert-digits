import LambertDigits.Resonance.CoverageGood
import LambertDigits.Resonance.HeightBands
import LambertDigits.Resonance.HeightScale

/-! # Spacing and atom budget for a class of positive lower mass -/

noncomputable section
open Filter Real
open scoped Topology
namespace LambertDigits.Resonance.Lattice.Colour
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) {r : ℕ} {κ : ℝ}

def scales (r : ℕ) (κ : ℝ) : Scales :=
  let ε := κ / 100
  let k := fun Y => (1/4) / (2 * log (2 : ℕ)) * nu d.majorantModel Y
  let hit := stripConstant 1 (ε / 2)
  let a := hit / (1 : ℕ) / (16 * r)
  ⟨2,r,1,ε,15,hit,k,fun Y => costConstant 2 a / varrho d.majorantModel Y *
      exp (-k Y * log (2 : ℕ))⟩

local notation "S" => scales d r κ

theorem valid (hr : 1 ≤ r) (hκ : 0 < κ) (hk' : κ ≤ 1) : (S).Valid d := by
  have he : 0 < κ / 100 := by positivity
  have hh := stripConstant_pos (by decide : 0 < (1 : ℕ)) (half_pos he)
  have ha : 0 < stripConstant 1 (κ / 100 / 2) / (1 : ℕ) / (16 * r) := by
    have hr' : 0 < r := hr
    positivity
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < (2 : ℕ))
  exact Scales.valid_profile d (le_refl 2) hr (by decide : 0 < (1 : ℕ)) he
    (by linarith) (by norm_num : 8 * ((1 : ℕ) : ℝ) ≤ 15) hh
    (by positivity : 0 < (1/4) / (2 * log (2 : ℕ)))
    (costConstant_pos (by norm_num : (1 : ℝ) ≤ 2) ha)

/-- The tolerance for the second remainder is smaller than the resolution
of the interval bound, since the latter has order λ to the power 3/8. -/
private theorem space (h : (S).Valid d) :
    ∀ᶠ Y in atTop, (L0 d.majorantModel Y : ℝ) ≤ (S).H d Y * (2 : ℝ) ^ (-(S).k Y) := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).tendsto_div_nhds_zero.comp
    (lambda_tendsto d.majorantModel)
  have he := h.hε
  filter_upwards [h.eventually_good, (lambda_tendsto d.majorantModel).eventually_gt_atTop 0,
    (nu_tendsto d.majorantModel).eventually_gt_atTop 0,
    (L0_div_nu_tendsto_zero d.majorantModel).eventually_le_const zero_lt_one,
    ht.eventually_le_const (by positivity : 0 < (S).ε / 4)] with Y hg hl hn hL hn'
  have hh : sqrt (lambda d.majorantModel Y) ≤ 2 * sqrt (mu d.majorantModel Y) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (mu_nonneg d.majorantModel Y)]
    linarith [hg.hμ]
  have hH : (S).ε / 4 * sqrt (lambda d.majorantModel Y) ≤ (S).H d Y := by
    linarith [mul_le_mul_of_nonneg_left hh he.le, hg.hlo]
  calc
    _ ≤ nu d.majorantModel Y := (div_le_one hn).mp hL
    _ ≤ (S).ε / 4 * lambda d.majorantModel Y ^ (3/8 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < lambda d.majorantModel Y ^ (3/8 : ℝ))).mp hn'
    _ = (S).ε / 4 * sqrt (lambda d.majorantModel Y) * (2 : ℝ) ^ (-(S).k Y) := by
      have hk : (S).k Y = (1/4) / (2 * log 2) * log (lambda d.majorantModel Y) := by
        simp only [scales, nu, Nat.cast_ofNat]
      rw [hk, scale_power (by norm_num : (1 : ℝ) < 2) hl, mul_assoc, sqrt_eq_rpow,
        ← Real.rpow_add hl]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

theorem budgets (h : (S).Valid d) :
    ∀ᶠ Y in atTop, ((S).grid d Y).Budget 2 (2 ^ r) (J d.majorantModel (2 ^ r) Y)
      (d.wordLengthNat Y) (d.coeff 1) 2 1 ((S).θ Y) ∧
      (((S).grid d Y).L₀ : ℝ) ≤ ((S).grid d Y).H * (2 : ℝ) ^ (-((S).grid d Y).k) := by
  have hq : (1 : ℝ) < (2 : ℕ) := by norm_num
  have hl := lambda_tendsto d.majorantModel
  have hγ : 1 ≤ |(d.coeff 1 : ℝ)| := by
    exact_mod_cast Int.one_le_abs d.coeff_one_ne_zero
  have hguard : ∀ᶠ Y in atTop,
      4 * 11 * |(d.coeff 1 : ℝ)| < ((2 : ℕ) : ℝ) ^ lambda d.majorantModel Y :=
    ((tendsto_rpow_atTop_of_base_gt_one _ hq).comp hl).eventually_gt_atTop _
  filter_upwards [h.eventually_good, space d h, hl.eventually_gt_atTop 0, hguard,
    h.k_tendsto.eventually_ge_atTop 2, d.wordLengthNat_tendsto.eventually_ge_atTop 1]
    with Y hu hspace hpos hguard' hk hL
  let P := (S).grid d Y
  have hsmall : ((2 : ℕ) : ℝ) ^ (-P.k) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hk)).trans ?_
    norm_num [Real.rpow_neg]
  have hroom : 1 ≤ (P.H : ℝ) * ((2 : ℕ) : ℝ) ^ (-P.k) := by
    rw [Nat.cast_ofNat]
    exact (show (1 : ℝ) ≤ L0 d.majorantModel Y by
      exact_mod_cast (show 1 ≤ L0 d.majorantModel Y from le_trans (by decide : 1 ≤ 2 * 1) hu.htL)
      ).trans hspace
  refine ⟨⟨hq, by exact_mod_cast h.base, hL, rfl, hγ, by norm_num, zero_lt_one, hu.hθ,
    mul_nonneg h.guard_pos.le hpos.le, hsmall, hu.htail, ?_, ?_⟩, hspace⟩
  · have hj : (P.H : ℝ) ≤ 6 * lambda d.majorantModel Y := by
      change ((S).H d Y : ℝ) ≤ _
      have hv : (0 : ℝ) ≤ Scales.vbar d Y := by exact_mod_cast hu.hv
      linarith [hu.hsmall, hu.hsum, Nat.cast_nonneg (α := ℝ) (L0 d.majorantModel Y)]
    have hE : envelope P 2 1 ≤ 11 * 2 ^ P.H := by
      have ht : (P.H : ℝ) < 2 ^ P.H := by exact_mod_cast Nat.lt_two_pow_self (n := P.H)
      unfold envelope
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := P.H)]
    exact scale_guard (by norm_num : (2 : ℝ) ≤ (2 : ℕ))
      (mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 15) hpos.le)
      hj (by norm_num) hguard' hE
  · exact P.cost_bound hq (by norm_num : (1 : ℝ) ≤ 2) zero_lt_one hu.hρ
      h.reserve_pos rfl hu.valid.hH hsmall hroom (by simpa only [one_mul] using hroom)

end LambertDigits.Resonance.Lattice.Colour
