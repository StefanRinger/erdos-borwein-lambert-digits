/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Scale estimates using only Mathlib. -/

namespace LambertDigits.Correlation.Construction

open Filter
open scoped Topology

noncomputable section

/-- The smaller absolute constant for shifts, moduli, and savings. -/
def asExponent (b τ : ℝ) : ℝ := b * τ / 8

/-- Radius of the uniform range of shifts and moduli. -/
def asRadius (a X : ℝ) : ℝ :=
  Real.exp (a * Real.sqrt (Real.log (Real.log X)))

lemma asExponent_pos {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    0 < asExponent b τ := by
  unfold asExponent
  positivity

lemma asRadius_pos (a X : ℝ) : 0 < asRadius a X := Real.exp_pos _

lemma asRadius_one_le {a : ℝ} (ha : 0 ≤ a) (X : ℝ) :
    1 ≤ asRadius a X :=
  Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))

lemma as_tendsto_lam :
    Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma as_tendsto_sqrt_lam :
    Tendsto (fun X : ℝ => Real.sqrt (Real.log (Real.log X))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp as_tendsto_lam

/-- Every fixed subexponential function of the form used here is eventually
below √X, including any fixed positive constant factor. -/
theorem as_eventually_exp_sqrt_lam_le_sqrt (c k : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      c * Real.exp (k * Real.sqrt (Real.log (Real.log X))) ≤ Real.sqrt X := by
  filter_upwards [as_tendsto_sqrt_lam.eventually
      (eventually_ge_atTop (2 * (|k| + |Real.log c| + 1))),
    as_tendsto_sqrt_lam.eventually (eventually_ge_atTop 1),
    as_tendsto_lam.eventually (eventually_ge_atTop 0),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℝ)] with X ht htone hlam hlog hX
  have ht0 : 0 ≤ Real.sqrt (Real.log (Real.log X)) := Real.sqrt_nonneg _
  have hcoeff : |k| + |Real.log c| + 1 ≤
      Real.sqrt (Real.log (Real.log X)) / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff ht0
  have hlogc : Real.log c ≤
      |Real.log c| * Real.sqrt (Real.log (Real.log X)) :=
    (le_abs_self _).trans
      (le_mul_of_one_le_right (abs_nonneg _) htone)
  have hkt : k * Real.sqrt (Real.log (Real.log X)) ≤
      |k| * Real.sqrt (Real.log (Real.log X)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) ht0
  have hsquare := Real.sq_sqrt hlam
  have hlamlog : Real.log (Real.log X) ≤ Real.log X :=
    (Real.log_le_sub_one_of_pos hlog).trans (by linarith)
  have hexponent : Real.log c + k * Real.sqrt (Real.log (Real.log X)) ≤
      Real.log X / 2 := by nlinarith
  calc
    c * Real.exp (k * Real.sqrt (Real.log (Real.log X))) =
        Real.exp (Real.log c + k * Real.sqrt (Real.log (Real.log X))) := by
      rw [Real.exp_add, Real.exp_log hc]
    _ ≤ Real.exp (Real.log X / 2) := Real.exp_le_exp.mpr hexponent
    _ = Real.sqrt X := by
      rw [← Real.log_sqrt hX.le, Real.exp_log (Real.sqrt_pos.2 hX)]

/-- The distance between two admissible shifts remains in the range for P. -/
theorem as_eventually_gap_le_supply {b τ : ℝ} (hb : 0 < b)
    (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 100) :
    ∀ᶠ X : ℝ in atTop,
      2 * asRadius (asExponent b τ) X ≤
        (asRadius b X) ^ (1 / 100 : ℝ) := by
  let d : ℝ := b / 100 - asExponent b τ
  have hbt : b * τ ≤ b / 100 := by
    have hh := mul_le_mul_of_nonneg_left hτsmall hb.le
    nlinarith
  have hd : 0 < d := by
    dsimp [d, asExponent]
    nlinarith
  filter_upwards [as_tendsto_sqrt_lam.eventually
    (eventually_ge_atTop (Real.log 2 / d))] with X ht
  have hm : Real.log 2 ≤ d * Real.sqrt (Real.log (Real.log X)) := by
    have hh := (div_le_iff₀ hd).mp ht
    nlinarith
  calc
    2 * asRadius (asExponent b τ) X =
        Real.exp (Real.log 2 + asExponent b τ * Real.sqrt (Real.log (Real.log X))) := by
      simp only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), asRadius]
    _ ≤ Real.exp ((b * Real.sqrt (Real.log (Real.log X))) * (1 / 100 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [d] at hm
      nlinarith
    _ = (asRadius b X) ^ (1 / 100 : ℝ) := by
      simpa only [asRadius] using
        Real.exp_mul (b * Real.sqrt (Real.log (Real.log X))) (1 / 100 : ℝ)

/-- The modulus loss uses only part of the saving in the prefix bound. -/
lemma as_modulus_saving {b τ X ℓ : ℝ} (hb : 0 < b) (hτ : 0 < τ)
    (hℓ : ℓ ≤ asRadius (asExponent b τ) X) :
    ℓ * Real.exp (-(b * τ * Real.sqrt (Real.log (Real.log X)))) ≤
      Real.exp (-(2 * asExponent b τ * Real.sqrt (Real.log (Real.log X)))) := by
  have ht : 0 ≤ Real.sqrt (Real.log (Real.log X)) := Real.sqrt_nonneg _
  have hbτ : 0 ≤ b * τ := mul_nonneg hb.le hτ.le
  have hbt := mul_nonneg hbτ ht
  calc
    ℓ * Real.exp (-(b * τ * Real.sqrt (Real.log (Real.log X)))) ≤
        asRadius (asExponent b τ) X *
          Real.exp (-(b * τ * Real.sqrt (Real.log (Real.log X)))) :=
      mul_le_mul_of_nonneg_right hℓ (Real.exp_pos _).le
    _ = Real.exp (asExponent b τ * Real.sqrt (Real.log (Real.log X)) -
        b * τ * Real.sqrt (Real.log (Real.log X))) := by
      rw [asRadius, ← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-(2 * asExponent b τ * Real.sqrt (Real.log (Real.log X)))) := by
      apply Real.exp_le_exp.mpr
      dsimp only [asExponent]
      nlinarith

/-- Deterministic boundary error: a cubic bound in the radius suffices. -/
lemma as_radius_boundary_error {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X)
    (hlarge : 2 * asRadius (3 * a) X ≤ Real.sqrt X) :
    asRadius a X * (asRadius a X + 1) / Real.sqrt X ≤
      Real.exp (-(a * Real.sqrt (Real.log (Real.log X)))) := by
  have hR : 1 ≤ asRadius a X := asRadius_one_le ha X
  have hR0 : 0 ≤ asRadius a X := (asRadius_pos a X).le
  have hmul := mul_le_mul_of_nonneg_right hlarge
    (Real.exp_pos (-(a * Real.sqrt (Real.log (Real.log X))))).le
  have heq : (2 * asRadius (3 * a) X) *
      Real.exp (-(a * Real.sqrt (Real.log (Real.log X)))) =
        2 * (asRadius a X) ^ 2 := by
    unfold asRadius
    rw [mul_assoc, ← Real.exp_add]
    have he : 3 * a * Real.sqrt (Real.log (Real.log X)) +
        -(a * Real.sqrt (Real.log (Real.log X))) =
          a * Real.sqrt (Real.log (Real.log X)) +
            a * Real.sqrt (Real.log (Real.log X)) := by ring
    rw [he, Real.exp_add]
    ring
  rw [heq] at hmul
  have hRprod := mul_nonneg hR0 (sub_nonneg.mpr hR)
  apply (div_le_iff₀ (Real.sqrt_pos.2 hX)).mpr
  nlinarith

/-- All large-X conditions needed for translation and normalization.
The constant a=bτ/8 is chosen before imposing a lower bound on X. -/
theorem as_eventual_scale_bounds {b τ : ℝ} (hb : 0 < b)
    (hτ : 0 < τ) (hτsmall : τ ≤ 1 / 100) :
    ∀ᶠ X : ℝ in atTop,
      0 < X ∧ 8 ≤ Real.sqrt X ∧
      1 ≤ asRadius (asExponent b τ) X ∧
      2 * asRadius (asExponent b τ) X ≤
        (asRadius b X) ^ (1 / 100 : ℝ) ∧
      asRadius (asExponent b τ) X ≤ Real.sqrt X / 4 ∧
      asRadius (asExponent b τ) X * (asRadius (asExponent b τ) X + 1) /
          Real.sqrt X ≤
        Real.exp (-(asExponent b τ * Real.sqrt (Real.log (Real.log X)))) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop 8),
    as_eventually_gap_le_supply hb hτ hτsmall,
    as_eventually_exp_sqrt_lam_le_sqrt 4 (asExponent b τ) (by norm_num),
    as_eventually_exp_sqrt_lam_le_sqrt 2 (3 * asExponent b τ) (by norm_num)]
      with X hX hsqrt hgap hsmall hboundary
  have ha : 0 ≤ asExponent b τ := (asExponent_pos hb hτ).le
  have hradius : asRadius (asExponent b τ) X ≤ Real.sqrt X / 4 := by
    change 4 * asRadius (asExponent b τ) X ≤ Real.sqrt X at hsmall
    linarith
  refine ⟨hX, hsqrt, asRadius_one_le ha X, hgap, hradius, ?_⟩
  exact as_radius_boundary_error ha hX hboundary

/-- Rounding and then shifting a large endpoint keeps it in the prefix
window [√X/2,3X]. The rounding error is at most one. -/
lemma as_shifted_endpoint_range {X u y m R : ℝ}
    (hX : 0 ≤ X) (hsqrt : 8 ≤ Real.sqrt X)
    (hR : R ≤ Real.sqrt X / 4) (hm : |m| ≤ R)
    (hu : Real.sqrt X ≤ u) (hupp : u ≤ 2 * X)
    (hylo : u - 1 ≤ y) (hyhi : y ≤ u) :
    Real.sqrt X / 2 ≤ y + m ∧ y + m ≤ 3 * X := by
  rcases abs_le.mp hm with ⟨hmlo, hmhi⟩
  have hXone : 1 ≤ X := Real.one_le_sqrt.mp (by linarith)
  have hroot : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hXone)
  constructor <;> linarith

/-- After translation, a prefix bound and a short boundary remainder are
normalized by ℓ/u. The scale bounds absorb all variable factors. -/
lemma as_normalized_sum_bound {b τ X ℓ u C N : ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (hX : 0 < X)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ asRadius (asExponent b τ) X)
    (hu : Real.sqrt X ≤ u) (hC : 0 ≤ C)
    (hboundary : asRadius (asExponent b τ) X *
        (asRadius (asExponent b τ) X + 1) / Real.sqrt X ≤
      Real.exp (-(asExponent b τ * Real.sqrt (Real.log (Real.log X)))))
    (hN : N ≤ C * u * Real.exp (-(b * τ * Real.sqrt (Real.log (Real.log X)))) +
      (asRadius (asExponent b τ) X + 1)) :
    ℓ / u * N ≤ (C + 1) *
      Real.exp (-(asExponent b τ * Real.sqrt (Real.log (Real.log X)))) := by
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hu0 : 0 < u := hsqrt.trans_le hu
  have ha : 0 ≤ asExponent b τ := (asExponent_pos hb hτ).le
  have hR : 0 ≤ asRadius (asExponent b τ) X := (asRadius_pos _ _).le
  have hRp : 0 ≤ asRadius (asExponent b τ) X + 1 := by positivity
  have hsaving := as_modulus_saving hb hτ hℓ
  have htwo : Real.exp (-(2 * asExponent b τ * Real.sqrt (Real.log (Real.log X)))) ≤
      Real.exp (-(asExponent b τ * Real.sqrt (Real.log (Real.log X)))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha (Real.sqrt_nonneg (Real.log (Real.log X)))]
  have hmain := mul_le_mul_of_nonneg_left (hsaving.trans htwo) hC
  have herr : ℓ * (asRadius (asExponent b τ) X + 1) / u ≤
      Real.exp (-(asExponent b τ * Real.sqrt (Real.log (Real.log X)))) := by
    calc
      _ ≤ asRadius (asExponent b τ) X * (asRadius (asExponent b τ) X + 1) / u :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ hRp) hu0.le
      _ ≤ asRadius (asExponent b τ) X * (asRadius (asExponent b τ) X + 1) /
          Real.sqrt X :=
        div_le_div_of_nonneg_left (mul_nonneg hR hRp) hsqrt hu
      _ ≤ _ := hboundary
  have hscaled := mul_le_mul_of_nonneg_left hN (div_nonneg hℓ0 hu0.le)
  have halg : ℓ / u *
      (C * u * Real.exp (-(b * τ * Real.sqrt (Real.log (Real.log X)))) +
        (asRadius (asExponent b τ) X + 1)) =
      C * (ℓ * Real.exp (-(b * τ * Real.sqrt (Real.log (Real.log X))))) +
        ℓ * (asRadius (asExponent b τ) X + 1) / u := by
    field_simp [hu0.ne'] <;> ring
  rw [halg] at hscaled
  nlinarith

/-- The only h-dependent numerical lower bound in the high-rank minor budget
holds uniformly for h≤L^(1/100). The quantifier over h follows the threshold. -/
theorem as_eventually_shift_minor_budget :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℕ, (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      4 * (h : ℝ) * Real.exp 1 ≤ L := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 99 / 100 by norm_num)).eventually
      (eventually_ge_atTop (4 * Real.exp 1)), eventually_gt_atTop (0 : ℝ)]
    with L hlarge hL
  intro h hh
  calc
    _ = (4 * Real.exp 1) * (h : ℝ) := by ring
    _ ≤ L ^ (99 / 100 : ℝ) * L ^ (1 / 100 : ℝ) :=
      mul_le_mul hlarge hh (Nat.cast_nonneg h) (Real.rpow_nonneg hL.le _)
    _ = L := by
      rw [← Real.rpow_add hL]
      norm_num

/-- The h-dependent boundary budget in `CanonicalComplexBin` needs no
h-dependent threshold: L≥1 already suffices for h≤L^(1/100). -/
lemma as_shift_le_exp_quarter {L : ℝ} (hL : 1 ≤ L) (h : ℕ)
    (hh : (h : ℝ) ≤ L ^ (1 / 100 : ℝ)) :
    (h : ℝ) ≤ Real.exp (L / 4) := by
  apply hh.trans
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)
  nlinarith

theorem as_eventually_shift_le_exp_quarter :
    ∀ᶠ L : ℝ in atTop, ∀ h : ℕ, (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (h : ℝ) ≤ Real.exp (L / 4) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  exact fun h hh => as_shift_le_exp_quarter hL h hh

end
end LambertDigits.Correlation.Construction
