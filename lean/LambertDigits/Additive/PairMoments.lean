import LambertDigits.Additive.Model.TamePairTransfer
import LambertDigits.Additive.Model.TamePairRates
import LambertDigits.Additive.CollisionExcess
import LambertDigits.Additive.Model.TamePoissonFamily
import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsMinus

/-!
# The positive second-moment error for the additive model

The sharp finite pair estimate is combined with the full positive
dilation excess. The two source orders give the factor two.
The boundary, remainder cap, coupling, and large prime squares are
handled by their actual vanishing C-dependent rates.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
theorem poisson_cell_incidence_pos (C : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      0 < TameParameters.J C Y (1 / 2) ∧ 0 < TameParameters.I C Y (1 / 2) := by
  filter_upwards [TameParameters.eventually_x0_lt_ell C] with Y hm
  refine ⟨TameParameters.J_pos C Y (by norm_num) (by norm_num) hm, ?_⟩
  apply Nat.mul_pos (M_pos Y (by norm_num) (by norm_num))
  unfold TameParameters.LPrime
  omega

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
theorem collision_mean_f_le (f : ℕ → ℕ) (Y : ℝ) :
    dilationCollisionMean_f f Y (1 / 2) ≤ 1 / 2 + excessF f Y := by
  have hM : (fullWords Y).Nonempty := by
    rw [← words_half_eq_full]
    exact card_pos.mp (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
  simpa only [dilationCollisionMean_f, M, words_half_eq_full,
    excess_f_eq, N] using
    LambertDigits.Poisson.Hits.mean_le_target_add_positive_excess (fullWords Y) hM
      (fun d => C_f f ((D Y : ℝ) * Y / d)) (1 / 2)

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
def pairMajorantF (f : ℕ → ℕ) (C : ℕ) (Y : ℝ) : ℝ :=
  2 * (1 + 4 * Q Y / N Y) *
    (1 / 2 + excessF f Y + collisionBoundaryMean_f C Y (1 / 2)) + pairCouplingError_f C Y

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
theorem pair_transfer_f_eventually {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
      (modelField f C Y (1 / 2) (goodClass C Y) K).Ptwo /
        TameParameters.I C Y (1 / 2) ≤ pairMajorantF f C Y := by
  filter_upwards [poisson_cell_incidence_pos C, eventually_four_Q_le_N,
    eventually_ge_atTop (1 : ℝ), lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1, eventually_p_le_window_upper]
      with Y hJI hN hY hlam hnu hPU
  intro K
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
  have ht := model_field_ptwo_transfer_normalized_sharp hf C hC Y (1 / 2) K
    hJI.2 hN hdQ hdP hcover hPU
  have hcoef : 0 ≤ 2 * (1 + 4 * (Q Y : ℝ) / N Y) := by
    have hNp : 0 < N Y := N_pos (by linarith)
    positivity
  apply ht.trans
  unfold pairMajorantF
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left
    (add_le_add (collision_mean_f_le f Y) le_rfl) hcoef

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
theorem pair_majorant_f_tendsto {f : ℕ → ℕ} (C : ℕ) {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (excessF f) l (𝓝 0)) :
    Tendsto (pairMajorantF f C) l (𝓝 1) := by
  have hq : Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using ((Q_div_N_tendsto.mono_left hl).const_mul 4)
  have hb := (collisionBoundaryMean_f_half_tendsto C).mono_left hl
  have hc := (pairCouplingError_f_tendsto C).mono_left hl
  have h := (((hq.const_add 1).const_mul 2).mul
    ((hex.const_add (1 / 2)).add hb)).add hc
  norm_num only [add_zero, mul_one, zero_add, mul_zero, mul_inv_cancel₀
    (by norm_num : (2 : ℝ) ≠ 0)] at h
  change Tendsto (fun Y => pairMajorantF f C Y) l (𝓝 1)
  exact h

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
theorem pair_upper_bound_f {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    ∀ᶠ Y in l, (F Y).Ptwo / TameParameters.J C Y (1 / 2) ≤
      pairMajorantF f C Y * ((TameParameters.I C Y (1 / 2) : ℝ) /
        TameParameters.J C Y (1 / 2)) := by
  filter_upwards [hF, (pair_transfer_f_eventually hf C hC).filter_mono hl,
    (poisson_cell_incidence_pos C).filter_mono hl] with Y hFY htransfer hJI
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  have hIr : (TameParameters.I C Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have h := mul_le_mul_of_nonneg_right (htransfer K)
    (div_nonneg (Nat.cast_nonneg (TameParameters.I C Y (1 / 2)))
      (Nat.cast_nonneg (TameParameters.J C Y (1 / 2))) :
        (0 : ℝ) ≤ TameParameters.I C Y (1 / 2) / TameParameters.J C Y (1 / 2))
  have heq : (modelField f C Y (1 / 2) (goodClass C Y) K).Ptwo /
      TameParameters.I C Y (1 / 2) *
        ((TameParameters.I C Y (1 / 2) : ℝ) / TameParameters.J C Y (1 / 2)) =
      (modelField f C Y (1 / 2) (goodClass C Y) K).Ptwo /
        TameParameters.J C Y (1 / 2) := by
    field_simp
  rwa [heq] at h

/-- Exactly the positive second-moment error of the existing window kernel.
Paper: thm:additive-shift (Theorem 4.1(ii)), reused second-moment comparison. -/
theorem positive_pair_error_f {f : ℕ → ℕ} (hf : Class f)
    (C : ℕ) (_hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (hex : Tendsto (excessF f) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ _ => 1)) /
        (TameParameters.J C Y (1 / 2) : ℝ))) l (𝓝 0) := by
  have hupper := (pair_majorant_f_tendsto C hl hex).mul
    ((poisson_incidence_cell_ratio C).mono_left hl)
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max (hupper.sub_const 1)
  norm_num only [mul_one, sub_self, max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun Y => le_max_left _ _)) _ hmax
  filter_upwards [pair_upper_bound_f hf C hC hl F hF,
    (poisson_cell_incidence_pos C).filter_mono hl] with Y hbound hJI
  apply max_le_max le_rfl
  rw [sub_div, (F Y).q_target_one,
    div_self (by exact_mod_cast hJI.1.ne')]
  linarith

#print axioms pair_transfer_f_eventually
#print axioms pair_majorant_f_tendsto
#check @positive_pair_error_f
#print axioms positive_pair_error_f

end LambertDigits.Additive.Model.TameModel
