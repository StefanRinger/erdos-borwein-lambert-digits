import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Arithmetic.Model.PoissonTail

/-!
# Poisson boundaries of the tame plus model

The model height is at most C*w and the arithmetic remainder at most w.
The central Poisson cut is therefore x0(C) - (C+1)*w. The entire independent
Poisson marginal law is retained. Every limit keeps C fixed.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

def poissonTailCut (C : ℕ) (Y : ℝ) : ℕ :=
  TameParameters.x0 C Y - (C + 1) * w Y

def poissonTailRate (C : ℕ) (Y : ℝ) : ℝ :=
  Real.exp (poissonMean Y) / (2 : ℝ) ^ poissonTailCut C Y

theorem poissonTailRate_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ poissonTailRate C Y := by
  unfold poissonTailRate
  positivity

theorem eventually_poissonTailCut_lower (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ Y : ℝ in atTop,
      (C + 1) * w Y ≤ TameParameters.x0 C Y ∧
      8 * lambda Y ≤ (poissonTailCut C Y : ℝ) := by
  have hsmall : Tendsto (fun Y => ((C : ℝ) + 1) * ((w Y : ℝ) / lambda Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using w_div_lambda_tendsto.const_mul ((C : ℝ) + 1)
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 8))]
    with Y hlam hw
  have hwbound : ((C : ℝ) + 1) * w Y ≤ 8 * lambda Y := by
    rw [← mul_div_assoc] at hw
    exact (div_le_iff₀ hlam).mp hw
  have hx : 16 * lambda Y ≤ (TameParameters.x0 C Y : ℝ) := by
    have hK : (16 : ℝ) ≤ TameParameters.K C := by
      exact_mod_cast TameParameters.K_ge_sixteen hC
    exact (mul_le_mul_of_nonneg_right hK hlam.le).trans
      (Nat.le_ceil ((TameParameters.K C : ℝ) * lambda Y))
  have hsmallNat : (C + 1) * w Y ≤ TameParameters.x0 C Y := by
    have hh : ((C : ℝ) + 1) * w Y ≤ (TameParameters.x0 C Y : ℝ) := by linarith
    exact_mod_cast hh
  refine ⟨hsmallNat, ?_⟩
  rw [poissonTailCut, Nat.cast_sub hsmallNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linarith

theorem eventually_poissonTailRate_le (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, poissonTailRate C Y ≤ Real.exp (-(2 * lambda Y)) := by
  have hmu := (tendsto_order.mp poisson_mean_div_lambda_tendsto).2 2 (by norm_num)
  filter_upwards [eventually_poissonTailCut_lower C hC, hmu,
    lambda_tendsto.eventually_gt_atTop 0] with Y hcut hmuY hlam
  have hmul : poissonMean Y ≤ 2 * lambda Y := (div_le_iff₀ hlam).mp hmuY.le
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (poissonTailCut C Y))
  have hpow : (2 : ℝ) ^ poissonTailCut C Y =
      Real.exp ((poissonTailCut C Y : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  unfold poissonTailRate
  rw [hpow, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  linarith [hcut.2]

theorem poissonTailRate_tendsto (C : ℕ) (hC : 1 ≤ C) :
    Tendsto (poissonTailRate C) atTop (𝓝 0) := by
  have hmajor : Tendsto (fun Y => Real.exp (-(2 * lambda Y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  exact squeeze_zero' (Eventually.of_forall (poissonTailRate_nonneg C))
    (eventually_poissonTailRate_le C hC) hmajor

theorem poisson_tail_parameter_threshold (C : ℕ) (hC : 1 ≤ C) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      (C + 1) * w Y ≤ TameParameters.x0 C Y ∧
      8 * lambda Y ≤ (poissonTailCut C Y : ℝ) := by
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (eventually_poissonTailCut_lower C hC)
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

theorem model_coupling_poisson_image (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (z : Fin (k C Y) → ℕ) :
    (K.law.image (fun nz => poissonPathEquiv C Y nz.2)).mass z =
      ∏ i, (modelZ C Y i).mass (z i) := by
  calc
    _ = ((modelShared C Y 0 (fun _ => True) s K).image Prod.fst).mass z :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = ∑' w, (modelShared C Y 0 (fun _ => True) s K).mass (z, w) :=
      DiscreteDistribution.image_fst_mass _ _
    _ = _ := model_shared_z C Y 0 (fun _ => True) s K z

theorem model_coupling_poisson_coordinate (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (i : Fin (k C Y)) (j : ℕ) :
    (K.law.image (fun nz => poissonPathEquiv C Y nz.2 i)).mass j =
      poissonMass (poissonMean Y) j := by
  calc
    _ = ((K.law.image (fun nz => poissonPathEquiv C Y nz.2)).image
        (fun z => z i)).mass j :=
      (DiscreteDistribution.image_composition_mass _ _ _ _).symm
    _ = ∑' z : Fin (k C Y) → ℕ,
        if z i = j then ∏ t, (modelZ C Y t).mass (z t) else 0 := by
      rw [DiscreteDistribution.image_mass]
      apply tsum_congr
      intro z
      rw [model_coupling_poisson_image]
      by_cases hz : z i = j <;> simp [hz]
    _ = (modelZ C Y i).mass j := product_coordinate_mass (modelZ C Y) i j
    _ = poissonMass (poissonMean Y) j := rfl

theorem model_coupling_poisson_tail (C : ℕ) (Y : ℝ) (s : Fin (Q Y))
    (K : TameParameters.ModelCoupling C Y s) (i : Fin (k C Y)) :
    K.law.eventMass (fun nz => poissonTailCut C Y < poissonPathEquiv C Y nz.2 i) ≤
      poissonTailRate C Y := by
  rw [← DiscreteDistribution.event_mass_image K.law
    (fun nz => poissonPathEquiv C Y nz.2 i) (fun j => poissonTailCut C Y < j)]
  simp only [DiscreteDistribution.eventMass, model_coupling_poisson_coordinate]
  exact poisson_tail_le (poisson_mean_nonneg Y) (poissonTailCut C Y)

#print axioms poissonTailRate_tendsto
#print axioms model_coupling_poisson_tail

end LambertDigits.Additive.Model.TameModel
