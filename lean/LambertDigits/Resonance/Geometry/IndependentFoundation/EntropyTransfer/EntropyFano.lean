import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option

/-!
# Quantitative entropy transfer on a varying finite alphabet

For two observables on the same finite weighted sample, the entropy loss
is at most `log 2 + P[X ≠ Y] * log |α|`.  The proof uses an explicit
erasure code and the already proved finite Gibbs inequality.  Its constants
are uniform in the alphabet, so it applies to growing digit words.

This is deliberately separate from fixed-alphabet uniform continuity.
No probability independence, asymptotic entropy assumption, or external
information-theoretic theorem is used.
-/

open Finset Real

namespace LambertDigits.Digits.Foundation.EntropyTransfer
namespace Sample

noncomputable section

variable {ι α : Type*} [DecidableEq α] (S : Sample ι)

/-- The actual probability that two observables disagree. -/
def disagreement (X Y : ι → α) : ℝ :=
  ∑ i ∈ S.s with X i ≠ Y i, S.w i

theorem disagreement_nonneg (X Y : ι → α) : 0 ≤ S.disagreement X Y :=
  sum_nonneg fun i hi => S.w_nonneg i (mem_filter.mp hi).1

theorem disagreement_le_one (X Y : ι → α) : S.disagreement X Y ≤ 1 := by
  rw [disagreement, ← S.sum_w]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun i hi _ => S.w_nonneg i hi

theorem disagreement_comm (X Y : ι → α) :
    S.disagreement X Y = S.disagreement Y X := by
  simp only [disagreement, ne_comm]

theorem disagreement_eq_sum (X Y : ι → α) :
    S.disagreement X Y = ∑ i ∈ S.s, if X i = Y i then 0 else S.w i := by
  rw [disagreement, sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases h : X i = Y i <;> simp [h]

/-- Only the value on an error needs to be recorded. -/
def erasureCode (X Y : ι → α) (i : ι) : Option α :=
  if X i = Y i then none else some (X i)

theorem erasureCode_decode (X Y : ι → α) (i : ι) :
    (erasureCode X Y i).getD (Y i) = X i := by
  by_cases h : X i = Y i <;> simp [erasureCode, h]

variable [Fintype α] [Nonempty α]

/-- The erasure variable costs one binary flag plus the error probability
times the logarithm of the complete alphabet size. -/
theorem H_erasureCode_le (X Y : ι → α) :
    S.H (erasureCode X Y) ≤ log 2 + S.disagreement X Y * log (Fintype.card α) := by
  let q : Option α → ℝ := fun a =>
    match a with
    | none => 1 / 2
    | some _ => 1 / (2 * (Fintype.card α : ℝ))
  have hc : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hqpos (a : Option α) : 0 < q a := by
    cases a <;> dsimp [q] <;> positivity
  have hqsum : ∑ a : Option α, q a = 1 := by
    rw [univ_option, sum_insertNone]
    simp only [q, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    <;> ring
  have h := S.H_le_crossEntropy (erasureCode X Y) q
    (fun a _ => (hqpos a).le) ?_ (fun i _ _ => hqpos (erasureCode X Y i))
  · refine h.trans_eq ?_
    have hlog (i : ι) :
        -log (q (erasureCode X Y i)) =
          log 2 + if X i = Y i then 0 else log (Fintype.card α) := by
      by_cases heq : X i = Y i
      · simp [erasureCode, heq, q, one_div, log_inv]
      · simp only [erasureCode, heq, ↓reduceIte, q, one_div, log_inv, neg_neg]
        rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hc.ne']
    unfold expectation
    simp_rw [hlog, mul_add]
    rw [sum_add_distrib, ← sum_mul, S.sum_w, one_mul, S.disagreement_eq_sum]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    by_cases heq : X i = Y i <;> simp [heq]
  · calc
      _ ≤ ∑ a : Option α, q a :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _ => (hqpos a).le)
      _ = 1 := hqsum

/-- A finite-sample Fano bound, valid uniformly for every finite alphabet. -/
theorem H_le_of_disagreement (X Y : ι → α) :
    S.H X ≤ S.H Y + log 2 + S.disagreement X Y * log (Fintype.card α) := by
  have hdet : S.H X ≤ S.H (fun i => (Y i, erasureCode X Y i)) := by
    apply S.H_le_of_determined
    intro i hi j hj heq
    have hy := congrArg Prod.fst heq
    have he := congrArg Prod.snd heq
    dsimp only at hy he
    rw [← erasureCode_decode X Y j, ← erasureCode_decode X Y i, hy, he]
  have hpair := S.H_pair_le Y (erasureCode X Y)
  have hcode := S.H_erasureCode_le X Y
  linarith

/-- Symmetric entropy continuity from an actual coupling. The alphabet is
allowed to depend on the scale at which this theorem is applied. -/
theorem abs_H_sub_le_of_disagreement (X Y : ι → α) :
    |S.H X - S.H Y| ≤ log 2 + S.disagreement X Y * log (Fintype.card α) := by
  have hxy := S.H_le_of_disagreement X Y
  have hyx := S.H_le_of_disagreement Y X
  rw [S.disagreement_comm Y X] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_H_sub_le_of_disagreement_le (X Y : ι → α) {δ : ℝ}
    (hδ : S.disagreement X Y ≤ δ) :
    |S.H X - S.H Y| ≤ log 2 + δ * log (Fintype.card α) := by
  have hc : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α))
  exact (S.abs_H_sub_le_of_disagreement X Y).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hδ (log_nonneg hc)))

/-- No separate probabilistic assumption is hidden in the exceptional event:
its mass is the literal finite sum of the sample weights. -/
theorem disagreement_le_event (X Y : ι → α) (E : ι → Prop)
    [DecidablePred E] (hagree : ∀ i ∈ S.s, ¬ E i → X i = Y i) :
    S.disagreement X Y ≤ ∑ i ∈ S.s with E i, S.w i := by
  unfold disagreement
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨his, hne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨his, by by_contra h; exact hne (hagree i his h)⟩
  · intro i hi _
    exact S.w_nonneg i (mem_filter.mp hi).1

theorem abs_H_sub_le_of_exception (X Y : ι → α) (E : ι → Prop)
    [DecidablePred E] (hagree : ∀ i ∈ S.s, ¬ E i → X i = Y i) :
    |S.H X - S.H Y| ≤ log 2 +
      (∑ i ∈ S.s with E i, S.w i) * log (Fintype.card α) :=
  S.abs_H_sub_le_of_disagreement_le X Y (S.disagreement_le_event X Y E hagree)

end
end Sample
end LambertDigits.Digits.Foundation.EntropyTransfer
