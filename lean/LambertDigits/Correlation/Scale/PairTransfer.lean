import LambertDigits.Correlation.Scale.Contract
import LambertDigits.Correlation.Scale.PairBound
import LambertDigits.Foundations.Canonical.Poisson_Hits.MarksPairBound

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open scoped BigOperators Topology

namespace LambertDigits.Correlation.Scale
set_option backward.isDefEq.respectTransparency false

private theorem minus_pair_transfer :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      (MinusArray.kernelField Y (1 / 2) (goodClass Y) K).Ptwo / I Y (1 / 2) ≤
        2 * (1 + 4 * (Q Y : ℝ) / N Y) *
          (MinusArray.collisionMean Y + collisionBoundaryMean Y (1 / 2)) +
          pairCouplingErrorSharp Y := by
  filter_upwards [minus_cell_incidence_pos, eventually_four_Q_le_N,
    lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper] with Y hJI hN hlam hnu hPU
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
  exact MinusArray.kernel_field_ptwo_transfer_normalized Y (1 / 2) K hJI.2 hN hdQ hdP hcover hPU

private theorem four_q_via_n {l : Filter ℝ} (hl : l ≤ atTop) :
    Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
  simpa only [mul_zero, mul_div_assoc] using (Q_div_N_tendsto.mono_left hl).const_mul 4

theorem minus_pair_error_from_mean {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y) (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (hEx : Tendsto (fun Y => max 0 (minusDeviation Y)) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ _ => 1)) / J Y (1 / 2))) l (𝓝 0) := by
  have hlim := ((((four_q_via_n hl).const_add 1).const_mul 2).mul
    ((hEx.const_add (1 / 2)).add (collisionBoundaryMean_half_tendsto.mono_left hl))).add
    (pair_coupling_error_sharp_tendsto.mono_left hl)
  norm_num only [add_zero, mul_one, zero_add, mul_zero,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] at hlim
  have hJI := minus_cell_incidence_pos.filter_mono hl
  refine pair_error (a := 1) (b := 1) ?_ (Eventually.of_forall fun Y => by positivity)
    ?_ ?_ hlim (minus_incidence_cell_ratio.mono_left hl)
  · exact hJI.mono fun Y hY => by exact_mod_cast hY.2.ne'
  · filter_upwards [hJI] with Y hY
    rw [(F Y).q_target_one, div_self (by exact_mod_cast hY.1.ne'), mul_one]
  · filter_upwards [hF, minus_pair_transfer.filter_mono hl,
      (eventually_gt_atTop (0 : ℝ)).filter_mono hl] with Y hFY ht hY
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    apply (ht K).trans
    apply add_le_add _ le_rfl
    have hbound : MinusArray.collisionMean Y ≤ 1 / 2 + max 0 (minusDeviation Y) := by
      have h := le_max_right 0 (minusDeviation Y)
      simp only [minusDeviation] at h ⊢
      linarith only [h]
    have hfactor : 0 ≤ (2 : ℝ) * (1 + 4 * (Q Y : ℝ) / N Y) := by
      have := N_pos hY
      positivity
    exact mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) hfactor

theorem tau_pair_error_from_mean (R : ℕ) (hR : 1 ≤ R) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, tauField Y R) (hF : ∀ᶠ Y in l, isTauModel Y R hR (F Y))
    (hEx : Tendsto (fun Y => max 0 (tauDeviation R Y)) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ => TauArray.target LambertDigits.Digits.Laws.elementaryMarkDensity R)) /
        (J Y (1 / 2) * TauArray.G R : ℕ))) l (𝓝 0) := by
  let a : ℝ := ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (LambertDigits.Digits.Laws.elementaryMarkDensity R γ) ^ 2
  have hlim := (((four_q_via_n hl).const_add 1).mul
    (((hEx.const_mul 2).const_add a).add ((collisionBoundaryMean_half_tendsto.mono_left hl).const_mul
      (2 * TauArray.G R : ℝ)))).add (tauPairError_tendsto.mono_left hl)
  simp only [add_zero, mul_zero, one_mul] at hlim
  have hJI := minus_cell_incidence_pos.filter_mono hl
  refine pair_error (a := a) (b := 1 / TauArray.G R) ?_
    (Eventually.of_forall fun Y => by positivity) ?_ ?_ hlim
    ((tau_incidence_cell_ratio R).mono_left hl)
  · exact hJI.mono fun Y hY => by exact_mod_cast hY.2.ne'
  · filter_upwards [hJI] with Y hY
    rw [tau_q_target_normalized _ R hY.1, div_eq_mul_inv, one_div]
  · filter_upwards [tau_model_pair_transfer_eventually R hR hl F hF,
      (eventually_gt_atTop (0 : ℝ)).filter_mono hl] with Y ht hY
    apply ht.trans
    unfold tauSourcesPairMajorant
    apply add_le_add _ le_rfl
    rw [show (2 : ℝ) * (1 + 4 * (Q Y : ℝ) / N Y) *
        ((∑ γ : LambertDigits.Digits.Laws.OddResidue R, tauCollisionMean R γ Y) +
          (TauArray.G R : ℝ) * collisionBoundaryMean Y (1 / 2)) =
        (1 + 4 * (Q Y : ℝ) / N Y) *
          (2 * (∑ γ : LambertDigits.Digits.Laws.OddResidue R, tauCollisionMean R γ Y) +
            (2 * TauArray.G R : ℝ) * collisionBoundaryMean Y (1 / 2)) by ring]
    have hbound : 2 * (∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Poisson.Hits.tauCollisionMean R γ Y) ≤
        a + 2 * max 0 (tauDeviation R Y) := by
      have h := le_max_right 0 (tauDeviation R Y)
      simp only [tauDeviation, tauTarget, ← sum_div] at h ⊢
      change (∑ γ : LambertDigits.Digits.Laws.OddResidue R, LambertDigits.Poisson.Hits.tauCollisionMean R γ Y) -
        a / 2 ≤ _ at h
      linarith only [h]
    have hfactor : 0 ≤ (1 : ℝ) + 4 * (Q Y : ℝ) / N Y := by
      have := N_pos hY
      positivity
    exact mul_le_mul_of_nonneg_left (add_le_add hbound le_rfl) hfactor

#check @minus_pair_error_from_mean
#check @tau_pair_error_from_mean
#print axioms minus_pair_error_from_mean
#print axioms tau_pair_error_from_mean
#print axioms minus_pair_transfer
#print axioms four_q_via_n
end LambertDigits.Correlation.Scale
