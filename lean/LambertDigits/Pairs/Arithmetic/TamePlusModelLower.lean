import LambertDigits.Additive.Model.TameIntensityLowerValue
import LambertDigits.Additive.Model.TameModelEmptyTheorem
import LambertDigits.Arithmetic.Model.CollisionBound

/-! # The actual tame-plus model has its unconditional pair lower moment -/
noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension.
The existing collision kernel and true first intensity give the original
model pair lower bound for every full or near dilation family. -/
theorem tamePlusModelPairLower {f : ℕ → ℕ} (hf : additive f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
      1-ε ≤ (modelField f C Y η (goodClass C Y) K).Ptwo / TameParameters.J C Y η := by
  obtain ⟨A, hA, hTeiler⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  obtain ⟨δ, hδ, hlast⟩ :=
    collision_lower_bound_at_small_errors LambertDigits.Probability.Coupling.core_collision_contract ε hε
  obtain ⟨Yb, _, hb⟩ := model_intensity_lower_value_threshold hf C hC1 hC η hη hηhalf δ hδ
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hη1 : η ≤ 1 := by linarith
  have hratio := (tendsto_order.mp (TameParameters.normalization_tendsto C)).2 2 (by norm_num)
  have hs2 := (normS2_tendsto A η).eventually (ge_mem_nhds hδ)
  have hcK := (norm_codegree_budget_tendsto ((C : ℝ)*A) η).eventually (ge_mem_nhds hδ)
  have heta := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  filter_upwards [eventually_ge_atTop Yd, eventually_ge_atTop Yb,
    D_tendsto.eventually_ge_atTop 3, TameParameters.eventually_x0_lt_ell C,
    hratio, hs2, hcK, heta, poisson_mean_tendsto.eventually_ge_atTop 2,
    nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
    with Y hdy hby hD hm hr hs hc he hμ hν hlog
  intro K
  let gut := goodClass C Y
  have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
    intro d hd hdD
    apply hYd Y hdy d hd
    have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    exact hdD.trans hself
  have hJ : 0 < TameParameters.J C Y η := TameParameters.J_pos C Y hη hη1 hm
  have hnorm := TameParameters.normalization_eq C Y η hη hη1 hm
  have hI : (TameParameters.I C Y η : ℝ) / TameParameters.J C Y η ≤ 2 := by
    rw [hnorm]
    exact hr.le
  have hrho : divisorDensity (D Y) ≤ A*rhoMajorant Y := hTeiler (D Y) hD
  have hK := model_field_norm_budget f C hA.le hη hηhalf hdQ hm hr.le hrho gut K
  have hcKbound := model_field_norm_codegree_budget f C hC1 hA.le hη gut K hK
  have hgeo := model_field_geometry hf C hC Y η hηhalf hdQ gut K
  have heta0 : 0 < eta0 Y := eta0_pos (by linarith)
  have hden : 0 < Real.log (1 / eta0 Y) := by linarith
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
  have hS : (modelField f C Y η gut K).s2Star (TameParameters.I C Y η)
      (mStar Y) (eta0 Y) / TameParameters.J C Y η ≤ normS2 A η Y :=
    S2_norm_le (modelField f C Y η gut K) (TameParameters.I C Y η) (mStar Y)
      (normBudget_nonneg hA.le hη Y) hK hfloor hm1 hI hden
  exact hlast (modelField f C Y η gut K) (TameParameters.I C Y η)
    (LambertDigits.Additive.Model.TameModel.codegree C Y) (mStar Y)
    (arrayMultiplicity C Y η gut) hgeo hJ (eta0 Y) heta0 he
    (model_field_atom f C Y η gut K hμ) hI (hb Y hby K)
    (hS.trans hs) (hcKbound.trans hc)

end LambertDigits.Pairs.Arithmetic
