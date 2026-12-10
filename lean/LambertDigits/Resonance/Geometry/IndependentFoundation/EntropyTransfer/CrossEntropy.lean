import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy

/-!
# Exact cross-entropy cancellation with remainder-dependent reference laws

The coarse variable may depend on the remainder pattern. Accordingly the
reference law is a separate subprobability row `Q w` for every `w`, not an
assumed marginal law independent of `w`. Gibbs applied to `P(W=w) Q w η`
proves the conditional cross-entropy inequality. Combining it with the
local joint-atom bound cancels the entire entropy of `(W,η)`, leaving only
`H(W)` as the remainder cost. No independence hypothesis is present.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer.Sample

open Finset Real

noncomputable section

variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (S : Sample ι)

lemma sum_reference_joint_le_one (W : ι → β) (η : ι → γ) (Q : β → γ → ℝ)
    (hQ : ∀ w e, 0 ≤ Q w e)
    (hrows : ∀ w, ∑ e ∈ S.s.image η, Q w e ≤ 1) :
    (∑ p ∈ S.s.image (fun i => (W i, η i)), S.law W p.1 * Q p.1 p.2) ≤ 1 := by
  calc
    (∑ p ∈ S.s.image (fun i => (W i, η i)), S.law W p.1 * Q p.1 p.2)
        ≤ ∑ p ∈ S.s.image W ×ˢ S.s.image η, S.law W p.1 * Q p.1 p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem W hi, Finset.mem_image_of_mem η hi⟩
      · intro p hp hpn
        exact mul_nonneg (S.law_nonneg W p.1) (hQ p.1 p.2)
    _ = ∑ w ∈ S.s.image W, S.law W w * (∑ e ∈ S.s.image η, Q w e) := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun w hw => by
        simpa only using (Finset.mul_sum (S.s.image η) (Q w) (S.law W w)).symm
    _ ≤ ∑ w ∈ S.s.image W, S.law W w := by
      apply Finset.sum_le_sum
      intro w hw
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hrows w) (S.law_nonneg W w)
    _ = 1 := S.sum_law W

/-- Conditional cross entropy is at least `H(W,η)-H(W)`, even when the reference rows
depend arbitrarily on `W`. -/
theorem conditional_crossEntropy_ge (W : ι → β) (η : ι → γ) (Q : β → γ → ℝ)
    (hQ : ∀ w e, 0 ≤ Q w e)
    (hrows : ∀ w, ∑ e ∈ S.s.image η, Q w e ≤ 1)
    (hpos : ∀ i ∈ S.s, 0 < S.w i → 0 < Q (W i) (η i)) :
    S.H (fun i => (W i, η i)) ≤
      S.H W + S.expectation (fun i => -Real.log (Q (W i) (η i))) := by
  have hgibbs := S.H_le_crossEntropy (fun i => (W i, η i))
    (fun p => S.law W p.1 * Q p.1 p.2)
    (fun p hp => mul_nonneg (S.law_nonneg W p.1) (hQ p.1 p.2))
    (S.sum_reference_joint_le_one W η Q hQ hrows)
    (fun i hi hwi => mul_pos (hwi.trans_le (S.w_le_law W hi)) (hpos i hi hwi))
  have heq : S.expectation
      (fun i => -Real.log (S.law W (W i) * Q (W i) (η i))) =
      S.H W + S.expectation (fun i => -Real.log (Q (W i) (η i))) := by
    rw [S.H_eq_expectation]
    unfold expectation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rcases (S.w_nonneg i hi).eq_or_lt with hz | hwi
    · simp only [← hz, zero_mul, add_zero]
    · rw [Real.log_mul (hwi.trans_le (S.w_le_law W hi)).ne' (hpos i hi hwi).ne']
      ring
  exact hgibbs.trans_eq heq

lemma reference_pos_of_joint_atom (C : ι → α) (W : ι → β) (η : ι → γ)
    (Q score : β → γ → ℝ)
    (hatom : ∀ c w e, S.law (fun i => (C i, (W i, η i))) (c, (w, e)) ≤
      Q w e * Real.exp (-score w e)) :
    ∀ i ∈ S.s, 0 < S.w i → 0 < Q (W i) (η i) := by
  intro i hi hwi
  have hp : 0 < S.law (fun i => (C i, (W i, η i))) (C i, (W i, η i)) :=
    hwi.trans_le (S.w_le_law _ hi)
  have hpq := hp.trans_le (hatom (C i) (W i) (η i))
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hpq

/-- Taking logarithms of a variable joint-atom bound retains the entire reference
cross entropy. -/
theorem joint_entropy_ge_score_add_reference
    (C : ι → α) (W : ι → β) (η : ι → γ) (Q score : β → γ → ℝ)
    (hatom : ∀ c w e, S.law (fun i => (C i, (W i, η i))) (c, (w, e)) ≤
      Q w e * Real.exp (-score w e)) :
    S.expectation (fun i => score (W i) (η i)) +
        S.expectation (fun i => -Real.log (Q (W i) (η i))) ≤
      S.H (fun i => (C i, (W i, η i))) := by
  have hQpos := S.reference_pos_of_joint_atom C W η Q score hatom
  rw [S.H_eq_expectation]
  unfold expectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  dsimp only
  rcases (S.w_nonneg i hi).eq_or_lt with hz | hwi
  · simp only [← hz, zero_mul, add_zero, le_refl]
  · have hp : 0 < S.law (fun j => (C j, (W j, η j))) (C i, (W i, η i)) :=
      hwi.trans_le (S.w_le_law _ hi)
    have hlog := Real.log_le_log hp (hatom (C i) (W i) (η i))
    rw [Real.log_mul (hQpos i hi hwi).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    have hneg : score (W i) (η i) + -Real.log (Q (W i) (η i)) ≤
        -Real.log (S.law (fun j => (C j, (W j, η j))) (C i, (W i, η i))) := by
      linarith
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hneg hwi.le

/-- Exact cancellation theorem. The coarse variable and the reference law may both
depend on the remainder; no independence is assumed. -/
theorem entropy_ge_expected_score_sub_entropy
    (C : ι → α) (W : ι → β) (η : ι → γ) (Q score : β → γ → ℝ)
    (hQ : ∀ w e, 0 ≤ Q w e)
    (hrows : ∀ w, ∑ e ∈ S.s.image η, Q w e ≤ 1)
    (hatom : ∀ c w e, S.law (fun i => (C i, (W i, η i))) (c, (w, e)) ≤
      Q w e * Real.exp (-score w e)) :
    S.expectation (fun i => score (W i) (η i)) - S.H W ≤ S.H C := by
  have hpos := S.reference_pos_of_joint_atom C W η Q score hatom
  have hcross := S.conditional_crossEntropy_ge W η Q hQ hrows hpos
  have hjoint := S.joint_entropy_ge_score_add_reference C W η Q score hatom
  have hsub := S.H_pair_le C (fun i => (W i, η i))
  linarith

end

end LambertDigits.Digits.Foundation.EntropyTransfer.Sample
