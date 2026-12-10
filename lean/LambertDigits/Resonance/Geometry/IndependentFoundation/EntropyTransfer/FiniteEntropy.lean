import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite Shannon entropy in nats

This isolated module uses an explicit finite weighted sample. Entropy is measured in nats throughout.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real

structure Sample (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  w_nonneg : ∀ i ∈ s, 0 ≤ w i
  sum_w : ∑ i ∈ s, w i = 1

namespace Sample

noncomputable section

variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (S : Sample ι)

def law (X : ι → α) (a : α) : ℝ := ∑ i ∈ S.s with X i = a, S.w i

def H (X : ι → α) : ℝ :=
  ∑ a ∈ S.s.image X, S.law X a * (-Real.log (S.law X a))

def expectation (f : ι → ℝ) : ℝ := ∑ i ∈ S.s, S.w i * f i

/-- Normalization of a concrete nonnegative finite weight system. -/
def ofWeights (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (htotal : 0 < ∑ i ∈ s, w i) : Sample ι where
  s := s
  w := fun i => w i / (∑ j ∈ s, w j)
  w_nonneg := fun i hi => div_nonneg (hw i hi) htotal.le
  sum_w := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ htotal.ne'

theorem law_ofWeights (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (htotal : 0 < ∑ i ∈ s, w i)
    (X : ι → α) (a : α) :
    (ofWeights s w hw htotal).law X a =
      (∑ i ∈ s with X i = a, w i) / (∑ i ∈ s, w i) := by
  simp only [law, ofWeights, div_eq_mul_inv, Finset.sum_mul]

theorem expectation_const (a : ℝ) : S.expectation (fun _ => a) = a := by
  unfold expectation
  rw [← Finset.sum_mul, S.sum_w, one_mul]

theorem law_nonneg (X : ι → α) (a : α) : 0 ≤ S.law X a :=
  Finset.sum_nonneg fun i hi => S.w_nonneg i (Finset.mem_filter.mp hi).1

theorem law_le_one (X : ι → α) (a : α) : S.law X a ≤ 1 := by
  rw [← S.sum_w]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i hi _ => S.w_nonneg i hi

theorem w_le_law (X : ι → α) {i : ι} (hi : i ∈ S.s) : S.w i ≤ S.law X (X i) :=
  Finset.single_le_sum
    (fun j hj => S.w_nonneg j (Finset.mem_filter.mp hj).1)
    (Finset.mem_filter.mpr ⟨hi, rfl⟩)

theorem sum_law_mul (X : ι → α) (f : α → ℝ) :
    (∑ a ∈ S.s.image X, S.law X a * f a) =
      ∑ i ∈ S.s, S.w i * f (X i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S.s) (t := S.s.image X) (g := X)
    (fun i hi => Finset.mem_image_of_mem X hi) (fun i => S.w i * f (X i))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [law, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem sum_law (X : ι → α) : ∑ a ∈ S.s.image X, S.law X a = 1 := by
  have h := S.sum_law_mul X (fun _ => 1)
  simpa only [mul_one, S.sum_w] using h

theorem exists_of_law_pos (X : ι → α) {a : α} (ha : 0 < S.law X a) :
    ∃ i ∈ S.s, X i = a ∧ 0 < S.w i := by
  by_contra hne
  push Not at hne
  have hnonpos : S.law X a ≤ 0 := Finset.sum_nonpos fun i hi =>
    hne i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  exact (not_le_of_gt ha) hnonpos

theorem H_eq_expectation (X : ι → α) :
    S.H X = S.expectation (fun i => -Real.log (S.law X (X i))) :=
  S.sum_law_mul X (fun a => -Real.log (S.law X a))

theorem H_nonneg (X : ι → α) : 0 ≤ S.H X := by
  apply Finset.sum_nonneg
  intro a ha
  exact mul_nonneg (S.law_nonneg X a)
    (neg_nonneg.mpr (Real.log_nonpos (S.law_nonneg X a) (S.law_le_one X a)))

theorem H_const (a : α) : S.H (fun _ => a) = 0 := by
  rw [S.H_eq_expectation]
  have hlaw : S.law (fun _ => a) a = 1 := by simpa only [law, Finset.filter_true] using S.sum_w
  simp only [hlaw, Real.log_one, neg_zero]
  exact S.expectation_const 0

/-- A derived maximum-atom bound gives its usual entropy lower bound. -/
theorem H_ge_neg_log_of_law_le (X : ι → α) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ a, S.law X a ≤ C) : -Real.log C ≤ S.H X := by
  rw [S.H_eq_expectation]
  calc
    -Real.log C = S.expectation (fun _ => -Real.log C) := (S.expectation_const _).symm
    _ ≤ S.expectation (fun i => -Real.log (S.law X (X i))) := by
      apply Finset.sum_le_sum
      intro i hi
      rcases (S.w_nonneg i hi).eq_or_lt with hz | hwi
      · simp only [← hz, zero_mul, le_refl]
      · have hp := hwi.trans_le (S.w_le_law X hi)
        exact mul_le_mul_of_nonneg_left
          (neg_le_neg ((Real.log_le_log_iff hp hC).mpr (hbound (X i)))) hwi.le

/-- Finite Gibbs inequality against nonnegative subprobability weights. -/
theorem gibbs_aux {δ : Type*} (T : Finset δ) (p q : δ → ℝ)
    (hp : ∀ a ∈ T, 0 ≤ p a) (hq : ∀ a ∈ T, 0 ≤ q a)
    (hpq : ∀ a ∈ T, 0 < p a → 0 < q a)
    (hsum : ∑ a ∈ T, q a ≤ ∑ a ∈ T, p a) :
    (∑ a ∈ T, p a * (-Real.log (p a))) ≤
      ∑ a ∈ T, p a * (-Real.log (q a)) := by
  have key : ∀ a ∈ T,
      p a * (-Real.log (p a)) - p a * (-Real.log (q a)) ≤ q a - p a := by
    intro a ha
    rcases (hp a ha).eq_or_lt with hz | hpos
    · rw [← hz]
      simpa using hq a ha
    · have hqpos := hpq a ha hpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [Real.log_div hqpos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hcancel : p a * (q a / p a - 1) = q a - p a := by field_simp
      rw [hcancel] at hmul
      nlinarith only [hmul]
  have hsum' := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum'
  linarith

theorem H_le_crossEntropy (X : ι → α) (q : α → ℝ)
    (hq : ∀ a ∈ S.s.image X, 0 ≤ q a)
    (hsum : ∑ a ∈ S.s.image X, q a ≤ 1)
    (hpos : ∀ i ∈ S.s, 0 < S.w i → 0 < q (X i)) :
    S.H X ≤ S.expectation (fun i => -Real.log (q (X i))) := by
  unfold H expectation
  rw [← S.sum_law_mul X (fun a => -Real.log (q a))]
  apply gibbs_aux _ _ _ (fun a _ => S.law_nonneg X a) hq
  · intro a ha hpa
    obtain ⟨i, hi, hXi, hwi⟩ := S.exists_of_law_pos X hpa
    rw [← hXi]
    exact hpos i hi hwi
  · simpa only [S.sum_law X] using hsum

theorem sum_pair_marginals_le_one (X : ι → α) (Y : ι → β) :
    (∑ p ∈ S.s.image (fun i => (X i, Y i)), S.law X p.1 * S.law Y p.2) ≤ 1 := by
  calc
    (∑ p ∈ S.s.image (fun i => (X i, Y i)), S.law X p.1 * S.law Y p.2)
        ≤ ∑ p ∈ S.s.image X ×ˢ S.s.image Y, S.law X p.1 * S.law Y p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem X hi, Finset.mem_image_of_mem Y hi⟩
      · intro p hp hpn
        exact mul_nonneg (S.law_nonneg X p.1) (S.law_nonneg Y p.2)
    _ = 1 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, S.sum_law Y, mul_one]
      exact S.sum_law X

/-- Subadditivity, proved with Gibbs rather than assumed as an entropy axiom. -/
theorem H_pair_le (X : ι → α) (Y : ι → β) :
    S.H (fun i => (X i, Y i)) ≤ S.H X + S.H Y := by
  have h := S.H_le_crossEntropy (fun i => (X i, Y i))
    (fun p => S.law X p.1 * S.law Y p.2)
    (fun p _ => mul_nonneg (S.law_nonneg X p.1) (S.law_nonneg Y p.2))
    (S.sum_pair_marginals_le_one X Y)
    (fun i hi hwi => mul_pos (hwi.trans_le (S.w_le_law X hi))
      (hwi.trans_le (S.w_le_law Y hi)))
  have heq : S.expectation
      (fun i => -Real.log (S.law X (X i) * S.law Y (Y i))) = S.H X + S.H Y := by
    rw [S.H_eq_expectation, S.H_eq_expectation]
    unfold expectation
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rcases (S.w_nonneg i hi).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul, add_zero]
    · rw [Real.log_mul (hpos.trans_le (S.w_le_law X hi)).ne'
        (hpos.trans_le (S.w_le_law Y hi)).ne']
      ring
  exact h.trans_eq heq

/-- Data processing for a function determined on the finite support. -/
theorem H_le_of_determined (X : ι → α) (Y : ι → β)
    (h : ∀ i ∈ S.s, ∀ j ∈ S.s, Y j = Y i → X j = X i) : S.H X ≤ S.H Y := by
  rw [S.H_eq_expectation, S.H_eq_expectation]
  apply Finset.sum_le_sum
  intro i hi
  rcases (S.w_nonneg i hi).eq_or_lt with hz | hpos
  · simp only [← hz, zero_mul, le_refl]
  · have hypos := hpos.trans_le (S.w_le_law Y hi)
    have hsub : S.law Y (Y i) ≤ S.law X (X i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hjs, hY⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hjs, h i hi j hjs hY⟩
      · intro j hj hjn
        exact S.w_nonneg j (Finset.mem_filter.mp hj).1
    exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hypos hsub)) hpos.le

theorem H_congr (X Y : ι → α) (h : ∀ i ∈ S.s, X i = Y i) : S.H X = S.H Y := by
  apply le_antisymm
  · apply S.H_le_of_determined X Y
    intro i hi j hj hY
    rw [h j hj, h i hi]
    exact hY
  · apply S.H_le_of_determined Y X
    intro i hi j hj hX
    rw [← h j hj, ← h i hi]
    exact hX

end

end Sample
end LambertDigits.Digits.Foundation.EntropyTransfer
