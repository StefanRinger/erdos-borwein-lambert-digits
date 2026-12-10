import LambertDigits.Arithmetic.Model.MinusKernelRates
import LambertDigits.Arithmetic.Model.KernelBound

/-! # The uniform minus model void theorem at fixed nearby dilations

S-V, S-B and S-P remain the named core contracts. The only arithmetic
theorem not established here is divisor density A.5. All parameter
and entropy errors are controlled by established majorants independent
of the selected model. Existence of a coupling is inserted from
Lemma only in the next reduction step.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.MinusArray

open PaperParameter PaperArray

theorem model_empty_threshold (hLeer : kernelContractEmpty)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hTeiler : divisorDensityLemmaA5)
    (η : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        Real.exp (-1) - ε ≤ (kernelField Y η gut K).empty := by
  obtain ⟨C, hC, hTeiler⟩ := hTeiler
  obtain ⟨B, hB, δ, hδ, hlast⟩ := empty_lower_bound_at_small_errors hLeer ε hε
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hη1 : η ≤ 1 := by linarith
  have hηhalf : η ≤ 1 / 2 := by linarith
  have hB0 : 0 < B := by linarith
  have hratio := (tendsto_order.mp normalization_tendsto).2 (1 + δ) (by linarith)
  have hratio2 := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  have hdelta := (normDelta_tendsto C η B).eventually (ge_mem_nhds hδ)
  have hs2 := (normS2_tendsto C η).eventually
    (ge_mem_nhds (by positivity : 0 < δ / (4 * B)))
  have heta := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        Real.exp (-1) - ε ≤ (kernelField Y η gut K).empty := by
    filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
      eventually_x0_lt_ell, hratio, hratio2, hdelta, hs2, heta,
      poisson_mean_tendsto.eventually_ge_atTop 2,
      nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
      with Y hdy hD hm hr hr2 hd hs he hμ hν hlog
    intro gut K
    have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
      intro d hd hdD
      apply hYd Y hdy d hd
      have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
      exact hdD.trans hself
    have hJ : 0 < J Y η := J_pos Y hη hη1 hm
    have hJr : (0 : ℝ) < J Y η := by exact_mod_cast hJ
    have hnorm := normalization_eq Y η hη hη1 hm
    have hI : (I Y η : ℝ) / J Y η ≤ 2 := by rw [hnorm]; exact hr2.le
    have hrho : divisorDensity (D Y) ≤ C * rhoMajorant Y := hTeiler (D Y) hD
    have hK := kernel_field_norm_budget hBudget hProjektion hC.le hη hηhalf hdQ hm hr2.le
      hrho gut K
    have hcK := kernel_field_norm_codegree_budget hC.le hη gut K hK
    have hgeo := kernel_field_geometry Y η hηhalf hdQ gut K
    have hμpos : 0 < poissonMean Y := by linarith
    have heta0 : 0 < eta0 Y := eta0_pos hμpos
    have hden : 0 < Real.log (1 / eta0 Y) := by linarith
    have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
    have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
    have hS : (kernelField Y η gut K).s2Star (I Y η) (mStar Y) (eta0 Y) / J Y η ≤
        normS2 C η Y :=
      S2_norm_le (kernelField Y η gut K) (I Y η) (mStar Y)
        (normBudget_nonneg hC.le hη Y) hK hfloor hm1 hI hden
    have hDel : (kernelField Y η gut K).deltaVoid (I Y η) (codegree Y) B ≤ δ := by
      exact (delta_norm_le (kernelField Y η gut K) (I Y η) (codegree Y) hJ hB0.le
        (norm_codegree_budget_nonneg hC.le hη Y) hI hcK).trans hd
    have hSscaled : 4 * B * (kernelField Y η gut K).s2Star
        (I Y η) (mStar Y) (eta0 Y) / J Y η ≤ δ := by
      have hh := mul_le_mul_of_nonneg_left (hS.trans hs) (by positivity : 0 ≤ 4 * B)
      calc
        _ = (4 * B) * ((kernelField Y η gut K).s2Star
          (I Y η) (mStar Y) (eta0 Y) / J Y η) := by ring
        _ ≤ (4 * B) * (δ / (4 * B)) := hh
        _ = δ := by field_simp
    have hb : (kernelField Y η gut K).b ≤ 1 + δ := by
      have hh := kernel_field_intensity Y η hηhalf hdQ gut K
      rw [hnorm] at hh
      exact hh.trans hr.le
    exact hlast (kernelField Y η gut K) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) hgeo hJ (eta0 Y) heta0 he
      (kernel_field_atom hBudget hProjektion Y η gut K hμ)
      (kernelField Y η gut K).Kbar_nonneg hb hDel hSscaled
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms model_empty_threshold

end LambertDigits.Arithmetic.Model.MinusArray
