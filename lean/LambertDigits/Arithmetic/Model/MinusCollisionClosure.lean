import LambertDigits.Arithmetic.Model.CollisionClosure
import LambertDigits.Arithmetic.Model.MinusCollisionBound
import LambertDigits.Arithmetic.Model.MinusCollisionTransfer

/-! # Proposition for n−ω(n)

The additional minus branch uses the same five model and core inputs
as the plus collision theorem. The statistic counts unordered source
pairs in the full dilation average. All real thresholds are uniform.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model

open PaperParameter PaperArray

/-- Proposition, unmarked minus case. Neither an upper collision
    theorem nor a void contract is imported.
-/
theorem collision_mean_minus_lower_of_contracts
    (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hTeiler : divisorDensityLemmaA5) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → 1 / 2 - ε ≤ MinusArray.collisionMean Y := by
  intro ε hε
  let delta : ℝ := min (1 / 4) (ε / 4)
  have hd : 0 < delta := lt_min (by norm_num) (by positivity)
  have hd4 : delta ≤ 1 / 4 := min_le_left _ _
  have hdε : 4 * delta ≤ ε := by
    have h := min_le_right (1 / 4 : ℝ) (ε / 4)
    dsimp [delta]
    linarith
  obtain ⟨YM, hYM, hModel⟩ := hModell
  obtain ⟨YK, hYK, hk⟩ :=
    MinusArray.model_collision_threshold hKollision hBudget hProjektion hTeiler delta hd
  obtain ⟨YR, hYR, hr⟩ := collision_transfer_rates_threshold_sharp delta hd
  have hratio := normalization_tendsto.eventually
    (ge_mem_nhds (show (1 : ℝ) < 1 + delta by linarith))
  have hq := (Q_div_N_tendsto.const_mul 4).eventually
    (ge_mem_nhds (show (4 : ℝ) * 0 < delta by simpa using hd))
  have hall : ∀ᶠ Y : ℝ in atTop, 1 / 2 - ε ≤ MinusArray.collisionMean Y := by
    filter_upwards [eventually_ge_atTop YM, eventually_ge_atTop YK,
      eventually_ge_atTop YR, eventually_ge_atTop (1 : ℝ), hratio, hq,
      eventually_x0_lt_ell, eventually_four_Q_le_N,
      lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
      eventually_p_le_window_upper]
      with Y hMY hKY hRY hY hn hqY hx hN hlam hnu hPU
    let K : ∀ s : Fin (Q Y), ModelCoupling Y s :=
      fun s => Classical.choice (hModel Y hMY s)
    have hJ : 0 < J Y (1 / 2) := J_pos Y (by norm_num) (by norm_num) hx
    have hJI : J Y (1 / 2) ≤ I Y (1 / 2) := by
      unfold J I
      apply Nat.mul_le_mul_left
      unfold LPrime
      omega
    have hI : 0 < I Y (1 / 2) := hJ.trans_le hJI
    have hIJ : (I Y (1 / 2) : ℝ) / J Y (1 / 2) ≤ 1 + delta := by
      rw [normalization_eq Y (1 / 2) (by norm_num) (by norm_num) hx]
      exact hn
    have hp := collision_incidence_lower_value
      (by exact_mod_cast hI) (by exact_mod_cast hJ) hd.le hd4 (hk Y hKY K) hIJ
    have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    have hdQ : ∀ d ∈ words Y (1 / 2), d ∣ Q Y := by
      intro d hw
      exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hw)
        ((dilations_le hw).trans hdsq)
    have hdP : ∀ d ∈ words Y (1 / 2), d ≤ P Y := by
      intro d hw
      exact (dilations_le hw).trans (hdsq.trans (D_sq_le_P hlam hnu))
    have hcover : ∀ d ∈ words Y (1 / 2), ∀ p : ℕ,
        p.Prime → p ≤ P Y → p ∣ Q Y / d := by
      intro d hw p hp hpP
      exact prime_dvd_Q_div hlam hnu (dilations_pos hw)
        (dilations_le hw) (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
    have ht := MinusArray.kernel_field_ptwo_transfer_normalized Y (1 / 2) K hI hN hdQ hdP hcover hPU
    have herrors := hr Y hRY
    have hc : 0 ≤ MinusArray.dilationCollisionMean Y (1 / 2) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg (fun d hw => Cminus_nonneg
        (div_nonneg (N_pos (by linarith)).le (Nat.cast_nonneg d)))
    have hb : 0 ≤ collisionBoundaryMean Y (1 / 2) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro d hw
      unfold collisionBoundary
      exact div_nonneg (by positivity)
        (div_nonneg (N_pos (by linarith)).le (Nat.cast_nonneg d))
    have hq0 : 0 ≤ 4 * (Q Y : ℝ) / N Y := by
      exact div_nonneg (by positivity) (N_pos (by linarith)).le
    have hqbound : 4 * (Q Y : ℝ) / N Y ≤ delta := by
      simpa only [mul_div_assoc] using hqY
    have hl := collision_mean_lower_value_algebra hd.le hd4 hp ht hc hb
      herrors.1 hq0 hqbound herrors.2
    change 1 / 2 - ε ≤ MinusArray.dilationCollisionMean Y (1 / 2)
    linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

#print axioms collision_mean_minus_lower_of_contracts

end LambertDigits.Arithmetic.Model
