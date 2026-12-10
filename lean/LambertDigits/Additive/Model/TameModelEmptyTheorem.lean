import LambertDigits.Additive.Model.TameKernelBudget
import LambertDigits.Arithmetic.Model.KernelBound
import LambertDigits.Probability.Coupling.FiniteContracts
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-!
# The fully established model void theorem for tame functions

The kernel contracts and divisor density are already established theorems.
The fixed growth constant C enlarges only the codegree majorant. The
conclusion is uniform in the class mask chosen before reading and in
every actual model coupling, on all real scales.
-/

noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

theorem model_empty_threshold {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        Real.exp (-1) - ε ≤ (modelField f C Y η gut K).empty := by
  obtain ⟨A, hA, hTeiler⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  obtain ⟨B, hB, δ, hδ, hlast⟩ :=
    empty_lower_bound_at_small_errors LambertDigits.Probability.Coupling.core_empty_contract ε hε
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hη1 : η ≤ 1 := by linarith
  have hB0 : 0 < B := by linarith
  have hCA : 0 ≤ (C : ℝ) * A := mul_nonneg (Nat.cast_nonneg C) hA.le
  have hratio := (tendsto_order.mp (TameParameters.normalization_tendsto C)).2
    (1 + δ) (by linarith)
  have hratio2 := (tendsto_order.mp (TameParameters.normalization_tendsto C)).2
    2 (by norm_num)
  have hdelta := (normDelta_tendsto ((C : ℝ) * A) η B).eventually (ge_mem_nhds hδ)
  have hs2 := (normS2_tendsto A η).eventually
    (ge_mem_nhds (by positivity : 0 < δ / (4 * B)))
  have heta := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        Real.exp (-1) - ε ≤ (modelField f C Y η gut K).empty := by
    filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
      TameParameters.eventually_x0_lt_ell C, hratio, hratio2, hdelta, hs2, heta,
      poisson_mean_tendsto.eventually_ge_atTop 2,
      nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
      with Y hdy hD hm hr hr2 hd hs he hμ hν hlog
    intro gut K
    have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
      intro d hd hdD
      apply hYd Y hdy d hd
      have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
      exact hdD.trans hself
    have hJ : 0 < TameParameters.J C Y η := TameParameters.J_pos C Y hη hη1 hm
    have hJr : (0 : ℝ) < TameParameters.J C Y η := by exact_mod_cast hJ
    have hnorm := TameParameters.normalization_eq C Y η hη hη1 hm
    have hI : (TameParameters.I C Y η : ℝ) / TameParameters.J C Y η ≤ 2 := by
      rw [hnorm]
      exact hr2.le
    have hrho : divisorDensity (D Y) ≤ A * rhoMajorant Y := hTeiler (D Y) hD
    have hK := model_field_norm_budget f C hA.le hη hηhalf hdQ hm hr2.le hrho gut K
    have hcK := model_field_norm_codegree_budget f C hC1 hA.le hη gut K hK
    have hgeo := model_field_geometry hf C hC Y η hηhalf hdQ gut K
    have hμpos : 0 < poissonMean Y := by linarith
    have heta0 : 0 < eta0 Y := eta0_pos hμpos
    have hden : 0 < Real.log (1 / eta0 Y) := by linarith
    have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
    have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
    have hS : (modelField f C Y η gut K).s2Star (TameParameters.I C Y η)
        (mStar Y) (eta0 Y) / TameParameters.J C Y η ≤ normS2 A η Y :=
      S2_norm_le (modelField f C Y η gut K) (TameParameters.I C Y η) (mStar Y)
        (normBudget_nonneg hA.le hη Y) hK hfloor hm1 hI hden
    have hDel : (modelField f C Y η gut K).deltaVoid
        (TameParameters.I C Y η) (codegree C Y) B ≤ δ := by
      exact (delta_norm_le (modelField f C Y η gut K)
        (TameParameters.I C Y η) (codegree C Y) hJ hB0.le
        (norm_codegree_budget_nonneg hCA hη Y) hI hcK).trans hd
    have hSscaled : 4 * B * (modelField f C Y η gut K).s2Star
        (TameParameters.I C Y η) (mStar Y) (eta0 Y) / TameParameters.J C Y η ≤ δ := by
      have hh := mul_le_mul_of_nonneg_left (hS.trans hs) (by positivity : 0 ≤ 4 * B)
      calc
        _ = (4 * B) * ((modelField f C Y η gut K).s2Star
          (TameParameters.I C Y η) (mStar Y) (eta0 Y) / TameParameters.J C Y η) := by ring
        _ ≤ (4 * B) * (δ / (4 * B)) := hh
        _ = δ := by field_simp
    have hb : (modelField f C Y η gut K).b ≤ 1 + δ := by
      have hh := model_field_intensity_le hf C hC Y η hηhalf hdQ gut K
      rw [hnorm] at hh
      exact hh.trans hr.le
    exact hlast (modelField f C Y η gut K) (TameParameters.I C Y η)
      (codegree C Y) (mStar Y) (arrayMultiplicity C Y η gut) hgeo hJ (eta0 Y) heta0 he
      (model_field_atom f C Y η gut K hμ)
      (modelField f C Y η gut K).Kbar_nonneg hb hDel hSscaled
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms model_empty_threshold

end LambertDigits.Additive.Model.TameModel
