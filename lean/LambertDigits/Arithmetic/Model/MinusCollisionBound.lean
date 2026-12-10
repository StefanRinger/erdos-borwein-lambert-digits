import LambertDigits.Arithmetic.Model.CollisionBound
import LambertDigits.Arithmetic.Model.MinusKernelRates
import LambertDigits.Arithmetic.Model.MinusIntensityLowerValue

/-!
# The S-K limit conclusion for the actual minus model field

The generic finite consequence of S-K is reused from the collision
limit module. Every geometry, reference atom and budget adapter here
explicitly concerns minus lists. The common arithmetic parameters
and rates remain unchanged.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model.MinusArray

open PaperParameter PaperArray

/-- All errors of the minus model field become small uniformly in the
    coupling. The intensity lower bound required by S-K initially remains
    visible as a local premise in the theorem statement. -/
theorem model_collision_threshold_with_intensity
    (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hTeiler : divisorDensityLemmaA5)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - delta ≤ (kernelField Y η gut K).b →
          1 - ε ≤ (kernelField Y η gut K).Ptwo / J Y η := by
  obtain ⟨C, hC, hTeiler⟩ := hTeiler
  obtain ⟨delta, hd, hlast⟩ :=
    collision_lower_bound_at_small_errors hKollision ε hε
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hη1 : η ≤ 1 := by linarith
  have hratio := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  have hs2 := (normS2_tendsto C η).eventually (ge_mem_nhds hd)
  have hcK := (norm_codegree_budget_tendsto C η).eventually (ge_mem_nhds hd)
  have heta := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - delta ≤ (kernelField Y η gut K).b →
          1 - ε ≤ (kernelField Y η gut K).Ptwo / J Y η := by
    filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
      eventually_x0_lt_ell, hratio, hs2, hcK, heta,
      poisson_mean_tendsto.eventually_ge_atTop 2,
      nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
      with Y hdy hD hm hr hs hc he hμ hν hlog
    intro gut K hb
    have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
      intro d hd hdD
      apply hYd Y hdy d hd
      have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
      exact hdD.trans hself
    have hJ : 0 < J Y η := J_pos Y hη hη1 hm
    have hnorm := normalization_eq Y η hη hη1 hm
    have hI : (I Y η : ℝ) / J Y η ≤ 2 := by rw [hnorm]; exact hr.le
    have hrho : divisorDensity (D Y) ≤ C * rhoMajorant Y := hTeiler (D Y) hD
    have hK := kernel_field_norm_budget hBudget hProjektion hC.le hη hηhalf hdQ hm hr.le
      hrho gut K
    have hcKbound := kernel_field_norm_codegree_budget hC.le hη gut K hK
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
    exact hlast (kernelField Y η gut K) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) hgeo hJ (eta0 Y) heta0 he
      (kernel_field_atom hBudget hProjektion Y η gut K hμ)
      hI hb (hS.trans hs) (hcKbound.trans hc)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hready
  refine ⟨delta, hd, max 1 Y₀, le_max_left _ _, ?_⟩
  intro Y hY
  exact hY₀ Y ((le_max_right _ _).trans hY)

/-- The closed minus model collision lower bound on the full half-word
    dilation family. The intensity lower bound is established; precisely
    S-K, S-B, S-P and the corresponding statement remain as inputs. Existence of the visible model
    coupling is supplied only in the arithmetic conclusion by Lemma.
-/
theorem model_collision_threshold (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hTeiler : divisorDensityLemmaA5) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y (1 / 2) (goodClass Y) K).Ptwo / J Y (1 / 2) := by
  obtain ⟨delta, hd, Yk, hYk, hk⟩ :=
    model_collision_threshold_with_intensity hKollision hBudget hProjektion hTeiler
      (1 / 2) (by norm_num) le_rfl ε hε
  obtain ⟨Yb, hYb, hb⟩ := model_intensity_lower_value_threshold delta hd
  refine ⟨max Yk Yb, hYk.trans (le_max_left _ _), ?_⟩
  intro Y hY K
  exact hk Y ((le_max_left _ _).trans hY) (goodClass Y) K
    (hb Y ((le_max_right _ _).trans hY) K)

#print axioms model_collision_threshold_with_intensity
#print axioms model_collision_threshold

end LambertDigits.Arithmetic.Model.MinusArray
