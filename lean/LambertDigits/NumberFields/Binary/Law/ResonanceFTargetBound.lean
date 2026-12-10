import LambertDigits.NumberFields.Binary.Law.ResonanceFTarget
import LambertDigits.NumberFields.Binary.Law.ResonanceHitsBound

/-! # The actual first main term with an explicit type-cut error -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped Topology BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def sourceMean (r C R γ P k : ℕ) (Y η : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * sourceWeightSum d r C R γ P k Y η s

def classCapError (r R γ P k : ℕ) : ℝ :=
  (2 * LambertDigits.Binary.badTypeError P k) * ∑ φ ∈ range t, d.classRate r R γ φ P k

theorem classCapError_nonneg (r R γ P k : ℕ) : 0 ≤ classCapError d r R γ P k := by
  apply mul_nonneg
  · exact mul_nonneg (by norm_num) (LambertDigits.Binary.badTypeError_nonneg _ _)
  · exact sum_nonneg (fun φ _ => (d.classRate_bounds _ _ _ _ _ _).1)

theorem classCapError_tendsto (r R γ : ℕ) :
    Tendsto (fun P : ℕ => classCapError d r R γ P (2 * P)) atTop (𝓝 0) := by
  apply squeeze_zero (fun P => classCapError_nonneg d r R γ P (2 * P))
    (fun P => mul_le_mul_of_nonneg_left (d.classRate_sum_le r R γ P (2 * P))
      (mul_nonneg (by norm_num) (LambertDigits.Binary.badTypeError_nonneg _ _)))
  simpa only [mul_zero, zero_mul] using
    (LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.const_mul 2).mul_const
      ((t : ℝ) * ((t : ℝ) / r))

/-- Exact integration of the finite weighted injection loss. -/
theorem f_target_loss (r C R γ P k : ℕ) (hr : 0 < r) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    0 ≤ sourceMean d r C R γ P k Y η -
      (field d r C R γ Y η (goodClass C Y) K).fTarget (target d r C R γ P k Y η) ∧
    sourceMean d r C R γ P k Y η -
      (field d r C R γ Y η (goodClass C Y) K).fTarget (target d r C R γ P k Y η) ≤
      ((t : ℝ) / r) * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) := by
  rw [field_Ftarget]
  have hpoint (s : Fin (Q Y)) := model_weighted_loss d r C R γ P k hr Y η
    (goodClass C Y) s (K s)
  have h0 := sum_nonneg (s := (univ : Finset (Fin (Q Y)))) (fun s _ =>
    mul_nonneg (initial_weight_nonneg Y s) (hpoint s).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (Q Y)))) (fun s _ =>
    mul_le_mul_of_nonneg_left (hpoint s).2 (initial_weight_nonneg Y s))
  simp only [mul_sub, sum_sub_distrib] at h0 h1
  have heq : (∑ s : Fin (Q Y), initialWeight Y s * ((t : ℝ) / r) *
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - (K s).law.mean
        (fun nz => hitsSum (modelPath d r C Y η (goodClass C Y) s nz)))) =
      ((t : ℝ) / r) * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) := by
    simp_rw [mul_sub, sum_sub_distrib]
    simp only [hitMean, ← mul_assoc, ← sum_mul, initial_weight_sum, one_mul]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro s _
    ring
  constructor
  · exact h0
  · calc
      _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * (((t : ℝ) / r) *
          ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - (K s).law.mean
            (fun nz => hitsSum (modelPath d r C Y η (goodClass C Y) s nz)))) := by
        simpa only [sourceMean, mul_sub, sum_sub_distrib] using h1
      _ = _ := by simpa only [mul_assoc] using heq

/-- The source label error remains visible at a fixed cap. -/
theorem f_target_lower_finite (r C R γ P k : ℕ) (hr : 0 < r) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (haQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hperiod : ∀ a ∈ words Y η, d.markPeriod r P k ∣ Q Y / a) :
    (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * d.classSquareMass r R γ P k -
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * classCapError d r R γ P k -
      ((t : ℝ) / r) * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) ≤
      (field d r C R γ Y η (goodClass C Y) K).fTarget (target d r C R γ P k Y η) := by
  have hlabel := (abs_le.mp (sourceWeightSum_initial_error d r C R γ P k Y η
    hS haQ hperiod)).1
  have hloss := (f_target_loss d r C R γ P k hr Y η K).2
  change -((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * classCapError d r R γ P k) ≤
    sourceMean d r C R γ P k Y η - _ at hlabel
  linarith

/-- First moment at a fixed cut, with its nonvanishing cap error stated
explicitly. The quantifier over actual couplings is uniform. -/
theorem f_target_lower_eventually (r C R γ P k : ℕ) (hr : 0 < r)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * (t * DataSourceModel.bound d) ≤ C)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s,
      d.classSquareMass r R γ P k - 2 * classCapError d r R γ P k - ε ≤
        (field d r C R γ Y η (goodClass C Y) K).fTarget (target d r C R γ P k Y η) /
          LambertDigits.Additive.Model.TameParameters.J C Y η := by
  have ht : 0 < t := d.one_le_t
  have hL : 0 < (t : ℝ) / r := div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hr)
  have hη1 : η ≤ 1 := by linarith
  filter_upwards [hitMean_deficit_eventually d r C hr hC htC η hη hηhalf
      (ε / ((t : ℝ) / r)) (div_pos hε hL),
    LambertDigits.Poisson.Hits.fixedPeriod_dvd_quotient_eventually (d.markPeriod r P k) (d.markPeriod_pos r P k),
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη hη1).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hdef hperiod hm hI2 hlam hnu
  intro K
  have haQ : ∀ a ∈ words Y η, a ∣ Q Y := by
    intro a ha
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos ha)
      ((dilations_le ha).trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
        (by decide : (2 : ℕ) ≠ 0)))
  have hF := f_target_lower_finite d r C R γ P k hr Y η K hS haQ
    (fun a ha => hperiod a (dilations_pos ha) (dilations_le ha))
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm
  have hI1 : 1 ≤ (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η := by
    apply (le_div_iff₀ hJ).mpr
    simp only [one_mul]
    have hn : LambertDigits.Additive.Model.TameParameters.J C Y η ≤ LambertDigits.Additive.Model.TameParameters.I C Y η := by
      apply Nat.mul_le_mul_left
      unfold LambertDigits.Additive.Model.TameParameters.LPrime
      omega
    exact_mod_cast hn
  have hmass : 0 ≤ d.classSquareMass r R γ P k := by
    unfold PartiallyActiveData.classSquareMass
    exact mul_nonneg hL.le (sum_nonneg (fun φ _ => sq_nonneg _))
  have hcap := classCapError_nonneg d r R γ P k
  have hmain := mul_le_mul_of_nonneg_right hI1 hmass
  have hcapbound := mul_le_mul_of_nonneg_right hI2 hcap
  have hloss := mul_le_mul_of_nonneg_left (hdef K).2 hL.le
  rw [mul_div_cancel₀ _ hL.ne'] at hloss
  have hh := div_le_div_of_nonneg_right hF hJ.le
  have hform : ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * d.classSquareMass r R γ P k -
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) * classCapError d r R γ P k -
      ((t : ℝ) / r) * ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K)) /
      LambertDigits.Additive.Model.TameParameters.J C Y η =
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
          d.classSquareMass r R γ P k -
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
          classCapError d r R γ P k -
      ((t : ℝ) / r) * (((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - hitMean d r C Y η K) /
          LambertDigits.Additive.Model.TameParameters.J C Y η) := by ring
  rw [hform] at hh
  linarith

/-- The one outer cut simultaneously approximates the target second
moment and removes the genuine gcd-label error. -/
theorem exists_good_target_cut (r R γ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℕ, (∀ p ∈ d.factors.S₀, p ≤ P) ∧
      |d.classSquareMass r R γ P (2 * P) - 2 * d.collisionConstant r R γ| ≤ ε ∧
      classCapError d r R γ P (2 * P) ≤ ε := by
  have hm := (d.classSquareMass_tendsto r R γ).eventually
    (Metric.ball_mem_nhds _ hε)
  have hc := (classCapError_tendsto d r R γ).eventually (ge_mem_nhds hε)
  obtain ⟨P, hP, hmP, hcP⟩ := (eventually_ge_atTop (d.factors.S₀.sup id) |>.and
    (hm.and hc)).exists
  refine ⟨P, ?_, ?_, hcP⟩
  · intro p hp
    exact (Finset.le_sup (f := id) hp).trans hP
  · exact (show |d.classSquareMass r R γ P (2 * P) - 2 * d.collisionConstant r R γ| < ε by
      simpa only [Metric.mem_ball, Real.dist_eq] using hmP).le

#print axioms classCapError_tendsto
#print axioms f_target_loss
#print axioms f_target_lower_finite
#print axioms f_target_lower_eventually
#print axioms exists_good_target_cut
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveClassField
