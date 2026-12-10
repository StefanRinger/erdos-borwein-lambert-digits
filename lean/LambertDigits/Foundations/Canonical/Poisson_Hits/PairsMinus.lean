import LambertDigits.Poisson.Hits.MomentsMinus
import LambertDigits.Foundations.Canonical.LambertDigits.Sieve.Shared.Excess

/-! # Positive collision excess and the pair hypothesis of S-W

Proposition, equation (3.52). The factor-two source-pair transfer
has already been established in `LambertDigits.Arithmetic.Model.MinusCollisionTransfer`.
Here it is applied to the **full** dilation mean and combined with the
**positive** excess. Neither an individual value `Cminus Y` nor a signed
replacement hypothesis is substituted for it.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- For a finite mean, the positive excess controls the mean from above.
The lemma only requires a nonempty set. -/
theorem mean_le_target_add_positive_excess {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / (s.card : ℝ) ≤
      a + (∑ i ∈ s, max 0 (f i - a)) / (s.card : ℝ) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  apply (div_le_iff₀ hc).2
  have hh : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (a + max 0 (f i - a)) := by
    apply sum_le_sum
    intro i hi
    have h := le_max_right 0 (f i - a)
    linarith
  calc
    (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (a + max 0 (f i - a)) := hh
    _ = (a + (∑ i ∈ s, max 0 (f i - a)) / (s.card : ℝ)) * s.card := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      field_simp

/-- The shared excess is nonnegative everywhere. -/
theorem excess_minus_nonneg (Y : ℝ) :
    0 ≤ LambertDigits.Sieve.Shared.excessMinus Y := by
  unfold LambertDigits.Sieve.Shared.excessMinus
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun d hd => le_max_left _ _)

/-- Full mean over `D/2 < d ≤ D`, without selecting a dilation according
to the sign of its collision excess. -/
theorem minus_collision_mean_le (Y : ℝ) :
    LambertDigits.Arithmetic.Model.MinusArray.collisionMean Y ≤ 1 / 2 + LambertDigits.Sieve.Shared.excessMinus Y := by
  have hM : (fullWords Y).Nonempty := by
    rw [← words_half_eq_full]
    exact card_pos.mp (M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))
  simpa only [LambertDigits.Arithmetic.Model.MinusArray.collisionMean_eq, LambertDigits.Sieve.Shared.excessMinus, N]
    using mean_le_target_add_positive_excess (fullWords Y) hM
      (fun d => Cminus ((D Y : ℝ) * Y / d)) (1 / 2)

/-- The explicit upper bound for `P₂/I`, after inserting the positive
excess into the existing source-pair transfer. -/
def minusPairMajorant (Y : ℝ) : ℝ :=
  2 * (1 + 4 * Q Y / N Y) *
    (1 / 2 + LambertDigits.Sieve.Shared.excessMinus Y + collisionBoundaryMean Y (1 / 2)) +
      pairCouplingErrorSharp Y

/-- The source-pair transfer eventually holds for every model coupling.
The factor two counts both orders of an unordered source pair. -/
theorem minus_pair_transfer_eventually :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
      (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).Ptwo / I Y (1 / 2) ≤
        minusPairMajorant Y := by
  filter_upwards [minus_cell_incidence_pos, eventually_four_Q_le_N,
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
  have ht := LambertDigits.Arithmetic.Model.MinusArray.kernel_field_ptwo_transfer_normalized
    Y (1 / 2) K hJI.2 hN hdQ hdP hcover hPU
  have hcoef : 0 ≤ 2 * (1 + 4 * (Q Y : ℝ) / N Y) := by
    have hNp : 0 < N Y := N_pos (by linarith)
    positivity
  refine ht.trans ?_
  unfold minusPairMajorant
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hcoef
  refine add_le_add ?_ le_rfl
  exact minus_collision_mean_le Y

/-- Vanishing positive excess on an arbitrary scale filter makes the
explicit pair majorant asymptotic to one. -/
theorem minus_pair_majorant_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0)) :
    Tendsto minusPairMajorant l (𝓝 1) := by
  have hq : Tendsto (fun Y => 4 * (Q Y : ℝ) / N Y) l (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using
      ((Q_div_N_tendsto.mono_left hl).const_mul 4)
  have hb := collisionBoundaryMean_half_tendsto.mono_left hl
  have hc := pair_coupling_error_sharp_tendsto.mono_left hl
  have h := (((hq.const_add 1).const_mul 2).mul
    ((hex.const_add (1 / 2)).add hb)).add hc
  norm_num only [add_zero, mul_one, zero_add, mul_zero, mul_inv_cancel₀
    (by norm_num : (2 : ℝ) ≠ 0)] at h
  change Tendsto (fun Y => minusPairMajorant Y) l (𝓝 1)
  unfold minusPairMajorant
  exact h

/-- The pair upper bound is normalized by the cell count using `I/J→1`. -/
theorem minus_pair_upper_bound {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y)) :
    ∀ᶠ Y in l, (F Y).Ptwo / J Y (1 / 2) ≤
      minusPairMajorant Y * ((I Y (1 / 2) : ℝ) / J Y (1 / 2)) := by
  filter_upwards [hF, minus_pair_transfer_eventually.filter_mono hl,
    minus_cell_incidence_pos.filter_mono hl] with Y hFY htransfer hJI
  obtain ⟨K, hK⟩ := hFY
  rw [hK]
  have hIr : (I Y (1 / 2) : ℝ) ≠ 0 := by exact_mod_cast hJI.2.ne'
  have h := mul_le_mul_of_nonneg_right (htransfer K)
    (div_nonneg (Nat.cast_nonneg (I Y (1 / 2)))
      (Nat.cast_nonneg (J Y (1 / 2))) : (0 : ℝ) ≤ I Y (1 / 2) / J Y (1 / 2))
  have heq :
      (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).Ptwo /
          I Y (1 / 2) * ((I Y (1 / 2) : ℝ) / J Y (1 / 2)) =
      (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y (1 / 2) (goodClass Y) K).Ptwo /
          J Y (1 / 2) := by
    field_simp
  rwa [heq] at h

/-- Exactly the one-sided pair hypothesis of the window core: the positive
part of `(P₂−Qλ)/J` tends to zero on the same set of scales. -/
theorem minus_positive_pair_error {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, minusField Y)
    (hF : ∀ᶠ Y in l, isMinusModel Y (F Y))
    (hex : Tendsto LambertDigits.Sieve.Shared.excessMinus l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((F Y).Ptwo - (F Y).qTarget (fun _ _ => 1)) / J Y (1 / 2))) l (𝓝 0) := by
  have hupper := (minus_pair_majorant_tendsto hl hex).mul
    (minus_incidence_cell_ratio.mono_left hl)
  have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max (hupper.sub_const 1)
  norm_num only [mul_one, sub_self, max_self] at hmax
  apply squeeze_zero' (Eventually.of_forall (fun Y => le_max_left _ _)) _ hmax
  filter_upwards [minus_pair_upper_bound hl F hF,
    minus_cell_incidence_pos.filter_mono hl] with Y hbound hJI
  apply max_le_max le_rfl
  rw [sub_div, (F Y).q_target_one,
    div_self (by exact_mod_cast hJI.1.ne')]
  linarith

#print axioms minus_collision_mean_le
#print axioms minus_pair_transfer_eventually
#print axioms minus_positive_pair_error

end LambertDigits.Poisson.Hits
