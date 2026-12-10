import LambertDigits.Arithmetic.Model.CollisionBound
import LambertDigits.Arithmetic.Model.CollisionTransferSharp

/-! # Proposition for n+ω(n)

The endpoint concerns the full dilation average over D/2<d≤D.
Source pairs are unordered, giving Poisson value 1/2.
All errors become small at one common real output threshold.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model

theorem collision_incidence_lower_value {P I J delta : ℝ}
    (hI : 0 < I) (hJ : 0 < J) (hd : 0 ≤ delta) (hd4 : delta ≤ 1 / 4)
    (hP : 1 - delta ≤ P / J) (hIJ : I / J ≤ 1 + delta) :
    1 - 2 * delta ≤ P / I := by
  have hp := (le_div_iff₀ hJ).mp hP
  have hij := (div_le_iff₀ hJ).mp hIJ
  apply (le_div_iff₀ hI).mpr
  calc
    (1 - 2 * delta) * I ≤ (1 - 2 * delta) * ((1 + delta) * J) :=
      mul_le_mul_of_nonneg_left hij (by linarith)
    _ ≤ (1 - delta) * J := by nlinarith [mul_nonneg (sq_nonneg delta) hJ.le]
    _ ≤ P := hp

theorem collision_mean_lower_value_algebra {p c b q e delta : ℝ}
    (hd : 0 ≤ delta) (hd4 : delta ≤ 1 / 4)
    (hp : 1 - 2 * delta ≤ p)
    (ht : p ≤ 2 * (1 + q) * (c + b) + e)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hbδ : b ≤ delta)
    (hq : 0 ≤ q) (hqδ : q ≤ delta) (heδ : e ≤ delta) :
    1 / 2 - 4 * delta ≤ c := by
  by_cases hcHalf : 1 / 2 ≤ c
  · linarith
  have hcb : c + b ≤ 1 / 2 + delta := by linarith
  have hm := mul_le_mul hqδ hcb (by linarith : 0 ≤ c + b) hd
  have hsq : delta ^ 2 ≤ delta / 4 := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hd4)]
  nlinarith

open PaperParameter PaperArray

/-- Proposition, unmarked plus case. Neither an upper collision
    theorem nor a void contract is imported.
-/
theorem collision_mean_lower_of_contracts
    (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hModell : modelLemma26) (hTeiler : divisorDensityLemmaA5) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → 1 / 2 - ε ≤ collisionMean Y := by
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
    model_collision_threshold hKollision hBudget hProjektion hTeiler delta hd
  obtain ⟨YR, hYR, hr⟩ := collision_transfer_rates_threshold_sharp delta hd
  have hratio := normalization_tendsto.eventually
    (ge_mem_nhds (show (1 : ℝ) < 1 + delta by linarith))
  have hq := (Q_div_N_tendsto.const_mul 4).eventually
    (ge_mem_nhds (show (4 : ℝ) * 0 < delta by simpa using hd))
  have hall : ∀ᶠ Y : ℝ in atTop, 1 / 2 - ε ≤ collisionMean Y := by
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
    have ht := kernel_field_ptwo_transfer_normalized_sharp Y (1 / 2) K hI hN hdQ hdP hcover hPU
    have herrors := hr Y hRY
    have hc : 0 ≤ dilationCollisionMean Y (1 / 2) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg (fun d hw => Cplus_nonneg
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
    change 1 / 2 - ε ≤ dilationCollisionMean Y (1 / 2)
    linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

#print axioms collision_mean_lower_of_contracts

end LambertDigits.Arithmetic.Model
