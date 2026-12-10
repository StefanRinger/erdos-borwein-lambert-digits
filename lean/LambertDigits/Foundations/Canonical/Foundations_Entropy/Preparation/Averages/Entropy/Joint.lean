import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic

/-! # Joint entropy and finite reconstruction

Generic finite-sample ingredients for the modular reconstruction and perturbation
estimates in Lemma. Gibbs' inequality proves subadditivity for a pair with possibly
different codomains. All statements ignore observable values outside the sample support.
-/

open Finset Real

namespace LambertDigits.Averages.Sample

variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (S : LambertDigits.Averages.Sample ι)

/-- Observables equal on the sample support have equal entropy.
-/
theorem H_congr (X Y : ι → α) (h : ∀ i ∈ S.s, X i = Y i) : S.H X = S.H Y := by
  apply le_antisymm
  · refine S.H_le_of_determined X Y fun i hi j hj hY => ?_
    rw [h j hj, h i hi]
    exact hY
  · refine S.H_le_of_determined Y X fun i hi j hj hX => ?_
    rw [← h j hj, ← h i hi]
    exact hX

/-- An observable constant on the sample support has zero entropy.
-/
theorem H_const (a : α) : S.H (fun _ => a) = 0 := by
  have h := S.H_le_logb_card (fun _ => a) {a} (fun _ _ => mem_singleton_self a)
  simp only [card_singleton, Nat.cast_one, logb_one] at h
  exact le_antisymm h (S.H_nonneg _)

/-- The product of marginal laws has mass at most one on the joint image.
-/
theorem sum_law_mul_law_le_one (X : ι → α) (Y : ι → β) :
    ∑ p ∈ S.s.image (fun i => (X i, Y i)), S.law X p.1 * S.law Y p.2 ≤ 1 := by
  calc ∑ p ∈ S.s.image (fun i => (X i, Y i)), S.law X p.1 * S.law Y p.2
      ≤ ∑ p ∈ S.s.image X ×ˢ S.s.image Y, S.law X p.1 * S.law Y p.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
          mul_nonneg (S.law_nonneg X p.1) (S.law_nonneg Y p.2))
        intro p hp
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨mem_image_of_mem X hi, mem_image_of_mem Y hi⟩
    _ = 1 := by
        rw [sum_product]
        simp_rw [← mul_sum, S.sum_law Y, mul_one]
        exact S.sum_law X

/-- Subadditivity for two observables with arbitrary codomains.
-/
theorem H_prod_le (X : ι → α) (Y : ι → β) :
    S.H (fun i => (X i, Y i)) ≤ S.H X + S.H Y := by
  have h := S.H_mul_log_two_le (fun i => (X i, Y i))
    (fun p => S.law X p.1 * S.law Y p.2)
    (fun p _ => mul_nonneg (S.law_nonneg X p.1) (S.law_nonneg Y p.2))
    (S.sum_law_mul_law_le_one X Y)
    (fun i hi hw => mul_pos (hw.trans_le (S.w_le_law X hi))
      (hw.trans_le (S.w_le_law Y hi)))
  have hsum : ∑ i ∈ S.s, S.w i * (-log (S.law X (X i) * S.law Y (Y i))) =
      (S.H X + S.H Y) * log 2 := by
    rw [add_mul, S.H_mul_log_two_eq_sum, S.H_mul_log_two_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases (S.w_nonneg i hi).eq_or_lt with hzero | hpos
    · rw [← hzero]
      simp
    · rw [log_mul (hpos.trans_le (S.w_le_law X hi)).ne'
        (hpos.trans_le (S.w_le_law Y hi)).ne']
      ring
  rw [hsum] at h
  exact le_of_mul_le_mul_right h log_two_pos'

/-- An observable determined by a pair has entropy at most the sum of the two marginal
entropies (Lemma--(4)).
-/
theorem H_le_add_of_determined (X : ι → α) (Y : ι → β) (Z : ι → γ)
    (h : ∀ i ∈ S.s, ∀ j ∈ S.s, Y j = Y i → Z j = Z i → X j = X i) :
    S.H X ≤ S.H Y + S.H Z := by
  refine (S.H_le_of_determined X (fun i => (Y i, Z i)) ?_).trans (S.H_prod_le Y Z)
  intro i hi j hj heq
  exact h i hi j hj (Prod.mk.inj heq).1 (Prod.mk.inj heq).2

/-- If a fibre of `Y` carries at most `k` values of `X`, then
`H(X) ≤ H(Y) + log₂ k`.
-/
theorem H_le_add_logb_of_fiber (X : ι → α) (Y : ι → β) (k : ℕ)
    (hk : ∀ b, ((S.s.image fun i => (X i, Y i)).filter fun p => p.2 = b).card ≤ k) :
    S.H X ≤ S.H Y + logb 2 k := by
  have hdet : S.H X ≤ S.H (fun i => (X i, Y i)) :=
    S.H_le_of_determined X _ (fun _ _ _ _ h => (Prod.mk.inj h).1)
  have hpair := S.H_pair_le X Y k hk
  have hdet' := mul_le_mul_of_nonneg_right hdet log_two_pos'.le
  have hcancel : logb 2 (k : ℝ) * log 2 = log k := by
    rw [logb, div_mul_cancel₀ _ log_two_pos'.ne']
  exact le_of_mul_le_mul_right (by nlinarith) log_two_pos'

/-- Reconstruction from a pair with at most `k` candidates costs at most `log₂ k`
additional bits.
-/
theorem H_le_add_add_logb_of_fiber (X : ι → α) (Y : ι → β) (Z : ι → γ) (k : ℕ)
    (hk : ∀ p, ((S.s.image fun i => (X i, (Y i, Z i))).filter fun q => q.2 = p).card ≤ k) :
    S.H X ≤ S.H Y + S.H Z + logb 2 k := by
  exact (S.H_le_add_logb_of_fiber X (fun i => (Y i, Z i)) k hk).trans
    (add_le_add (S.H_prod_le Y Z) le_rfl)

end LambertDigits.Averages.Sample
