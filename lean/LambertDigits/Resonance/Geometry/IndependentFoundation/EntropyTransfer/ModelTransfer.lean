import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CrossEntropy
import Mathlib.Data.Fintype.Basic

/-!
# Dropping an arbitrarily coupled remainder condition

The actual sample and the model have the same marginal of `X`. Both the
output and the coarse recording may depend on a completely coupled
remainder `W`. At every fixed `w`, dropping the event `W=w` gives the
model joint-atom bound, after which the conditional cross-entropy theorem
applies. Independence of `X` and `W` is not a hypothesis.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer.Sample

open Finset

noncomputable section

variable {ι Ω α β γ : Type*}
variable [DecidableEq Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (S : Sample ι)

lemma law_eq_zero_of_not_mem_image (X : ι → α) {a : α} (ha : a ∉ S.s.image X) :
    S.law X a = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨his, hXi⟩ := Finset.mem_filter.mp hi
  exact (ha (hXi ▸ Finset.mem_image_of_mem X his)).elim

lemma law_eq_expectation_indicator (X : ι → α) (a : α) :
    S.law X a = S.expectation (fun i => if X i = a then 1 else 0) := by
  simp only [law, expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero]

theorem expectation_eq_sum_law_all [Fintype Ω] (X : ι → Ω) (f : Ω → ℝ) :
    S.expectation (fun i => f (X i)) = ∑ x : Ω, S.law X x * f x := by
  rw [show S.expectation (fun i => f (X i)) =
      ∑ x ∈ S.s.image X, S.law X x * f x from (S.sum_law_mul X f).symm]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x hx hxn
  rw [S.law_eq_zero_of_not_mem_image X hxn, zero_mul]

theorem expectation_of_same_marginal [Fintype Ω] (T : Sample Ω) (X : ι → Ω)
    (hmarginal : ∀ x, S.law X x = T.law (fun z => z) x) (f : Ω → ℝ) :
    S.expectation (fun i => f (X i)) = T.expectation f := by
  rw [S.expectation_eq_sum_law_all X f,
    T.expectation_eq_sum_law_all (fun z => z) f]
  exact Finset.sum_congr rfl fun x hx => by rw [hmarginal x]

theorem law_of_same_marginal [Fintype Ω] (T : Sample Ω) (X : ι → Ω)
    (hmarginal : ∀ x, S.law X x = T.law (fun z => z) x) (f : Ω → α) (a : α) :
    S.law (fun i => f (X i)) a = T.law f a := by
  rw [S.law_eq_expectation_indicator, T.law_eq_expectation_indicator]
  exact S.expectation_of_same_marginal T X hmarginal (fun x => if f x = a then 1 else 0)

/-- The true joint atom is bounded by the fixed-remainder model atom purely by set inclusion. -/
theorem joint_atom_le_fixed_model [Fintype Ω] (T : Sample Ω) (X : ι → Ω) (W : ι → β)
    (F : β → Ω → α) (G : β → Ω → γ)
    (hmarginal : ∀ x, S.law X x = T.law (fun z => z) x)
    (c : α) (w : β) (e : γ) :
    S.law (fun i => (F (W i) (X i), (W i, G (W i) (X i)))) (c, (w, e)) ≤
      T.law (fun x => (F w x, G w x)) (c, e) := by
  rw [← S.law_of_same_marginal T X hmarginal (fun x => (F w x, G w x)) (c, e)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨his, heq⟩ := Finset.mem_filter.mp hi
    have hw : W i = w := congrArg (fun p => p.2.1) heq
    have hc : F (W i) (X i) = c := congrArg Prod.fst heq
    have he : G (W i) (X i) = e := congrArg (fun p => p.2.2) heq
    rw [hw] at hc he
    exact Finset.mem_filter.mpr ⟨his, Prod.ext hc he⟩
  · intro i hi hin
    exact S.w_nonneg i (Finset.mem_filter.mp hi).1

/-- A local model theorem and the true marginal suffice for the arbitrary-coupling
entropy transfer, including remainder-dependent coarse recording. -/
theorem entropy_transfer_from_model [Fintype Ω]
    (T : Sample Ω) (X : ι → Ω) (W : ι → β)
    (F : β → Ω → α) (G : β → Ω → γ) (Q score : β → γ → ℝ)
    (hmarginal : ∀ x, S.law X x = T.law (fun z => z) x)
    (hQ : ∀ w e, 0 ≤ Q w e)
    (hrows : ∀ w, ∑ e ∈ S.s.image (fun i => G (W i) (X i)), Q w e ≤ 1)
    (hlocal : ∀ w c e, T.law (fun x => (F w x, G w x)) (c, e) ≤
      Q w e * Real.exp (-score w e)) :
    S.expectation (fun i => score (W i) (G (W i) (X i))) - S.H W ≤
      S.H (fun i => F (W i) (X i)) := by
  apply S.entropy_ge_expected_score_sub_entropy
    (fun i => F (W i) (X i)) W (fun i => G (W i) (X i)) Q score hQ hrows
  intro c w e
  exact (S.joint_atom_le_fixed_model T X W F G hmarginal c w e).trans (hlocal w c e)

end

end LambertDigits.Digits.Foundation.EntropyTransfer.Sample
