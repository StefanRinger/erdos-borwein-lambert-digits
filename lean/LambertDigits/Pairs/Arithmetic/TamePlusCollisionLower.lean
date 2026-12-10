import LambertDigits.Pairs.Arithmetic.TamePlusModelLower
import LambertDigits.Pairs.Arithmetic.TamePlusBoundaryRates
import LambertDigits.Additive.Model.TamePairTransfer
import LambertDigits.Arithmetic.Model.CollisionClosure

/-! # The true full and near tame-plus collision lower bounds -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: prop:arith-interface (Proposition 3.3(i)), tame-plus extension.
The actual collision mean has lower value one half, for the full family
and every fixed near family, with no upper pair or correlation input. -/
theorem tamePlusCollisionMeanLower {f : ℕ → ℕ} (hf : Class f) (hz : tame f)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, 1/2-ε ≤ dilationCollisionMean_f f Y η := by
  obtain ⟨C, hC1, hC⟩ := hz
  let δ : ℝ := min (1/4) (ε/4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd4 : δ ≤ 1/4 := min_le_left _ _
  have hdε : 4*δ ≤ ε := by
    have h := min_le_right (1/4 : ℝ) (ε/4)
    dsimp only [δ]
    linarith
  obtain ⟨YM, _, hModel⟩ := TameParameters.model_coupling_threshold C
  have hlow := tamePlusModelPairLower hf.additive C hC1 hC η hη hηhalf δ hδ
  have hratio := (TameParameters.normalization_tendsto C).eventually
    (ge_mem_nhds (show (1 : ℝ)<1+δ by linarith))
  have hq := (Q_div_N_tendsto.const_mul 4).eventually
    (ge_mem_nhds (show (4 : ℝ)*0<δ by simpa using hδ))
  have hb := (tamePlusBoundaryMeanTendsto C η hη hηhalf).eventually (ge_mem_nhds hδ)
  have he := (pairCouplingError_f_tendsto C).eventually (ge_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop YM, eventually_ge_atTop (1 : ℝ),
    hlow, hratio, hq, hb, he, TameParameters.eventually_x0_lt_ell C,
    eventually_four_Q_le_N, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper]
    with Y hMY hY hlo hn hqY hbY heY hx hN hlam hnu hPU
  let K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s :=
    fun s => Classical.choice (hModel Y hMY s)
  have hJ : 0 < TameParameters.J C Y η :=
    TameParameters.J_pos C Y hη (by linarith) hx
  have hJI : TameParameters.J C Y η ≤ TameParameters.I C Y η := by
    unfold TameParameters.J TameParameters.I
    apply Nat.mul_le_mul_left
    unfold TameParameters.LPrime
    omega
  have hI : 0 < TameParameters.I C Y η := hJ.trans_le hJI
  have hIJ : (TameParameters.I C Y η : ℝ) / TameParameters.J C Y η ≤ 1+δ := by
    rw [TameParameters.normalization_eq C Y η hη (by linarith) hx]
    exact hn
  have hp := collision_incidence_lower_value
    (by exact_mod_cast hI) (by exact_mod_cast hJ) hδ.le hd4 (hlo K) hIJ
  have hdsq : D Y ≤ D Y^2 := by nlinarith [D_pos Y]
  have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
    intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd)
      ((dilations_le hd).trans hdsq)
  have hdP : ∀ d ∈ words Y η, d ≤ P Y := by
    intro d hd
    exact (dilations_le hd).trans (hdsq.trans (D_sq_le_P hlam hnu))
  have hcover : ∀ d ∈ words Y η, ∀ p : ℕ,
      p.Prime → p ≤ P Y → p ∣ Q Y / d := by
    intro d hd p hp hpP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hd) (dilations_le hd)
      (Nat.mem_primesLE.mpr ⟨hpP,hp⟩)
  have ht := model_field_ptwo_transfer_normalized_sharp hf C hC Y η K hI hN hdQ hdP hcover hPU
  have hc : 0 ≤ dilationCollisionMean_f f Y η := by
    unfold dilationCollisionMean_f
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro d hd
    unfold C_f
    exact div_nonneg (Nat.cast_nonneg _) (by unfold N; positivity)
  have hb0 := collisionBoundaryMean_f_nonneg C (by linarith : (0 : ℝ)≤Y) η
  have hq0 : 0 ≤ 4*(Q Y : ℝ)/N Y := div_nonneg (by positivity) (N_pos (by linarith)).le
  have hqbound : 4*(Q Y : ℝ)/N Y ≤ δ := by simpa only [mul_div_assoc] using hqY
  have hlast := collision_mean_lower_value_algebra hδ.le hd4 hp ht hc hb0 hbY hq0 hqbound heY
  linarith

end LambertDigits.Pairs.Arithmetic
