import LambertDigits.Resonance.SplitProduct
import LambertDigits.Resonance.Geometry.Converse.IntervalTower

/-! # Recovering the selected splits from a word in a single row -/

noncomputable section
open Finset Real
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {ι : Type*} [DecidableEq ι] {D : Parameters} {w f : ι → ℝ} {A : Finset ι}

/-- The difference between two placements at each site, including the
constant multiplier. Its smallest nonzero magnitude is the scale. -/
structure Spaced (D : Parameters) (A : Finset ι) (w f : ι → ℝ) : Prop where
  positive : ∀ i ∈ A, 0 < w i
  gap : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
    8 * D.radius * w i ≤ w j ∨ 8 * D.radius * w j ≤ w i
  large : ∀ i ∈ A, f i ≠ 0 → w i ≤ |f i|
  small : ∀ i ∈ A, |f i| ≤ 2 * D.radius * w i

namespace Spaced

omit [DecidableEq ι] in
theorem subset (h : Spaced D A w f) {T : Finset ι} (hT : T ⊆ A) : Spaced D T w f :=
  ⟨fun i hi => h.positive i (hT hi), fun i hi j hj => h.gap i (hT hi) j (hT hj),
    fun i hi => h.large i (hT hi), fun i hi => h.small i (hT hi)⟩

theorem below (h : Spaced D A w f) {i : ι} (hi : i ∈ A)
    (hmax : ∀ j ∈ A, w j ≤ w i) (j : ι) (hj : j ∈ A.erase i) :
    8 * D.radius * w j ≤ w i := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp hj
  refine (h.gap j hmem i hi hne).resolve_right (fun ha => ?_)
  have hw := h.positive i hi
  linarith [hmax j hmem, mul_le_mul_of_nonneg_right D.radius_ge hw.le]

theorem total_width (h : Spaced D A w f) (W : ℝ) (hW : 0 ≤ W)
    (hb : ∀ j ∈ A, w j ≤ W) : |∑ i ∈ A, f i| ≤ 4 * D.radius * W := by
  induction A using Finset.strongInductionOn generalizing W with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image A w hn
      have hp := h.positive i hi
      have hr : 0 < 8 * D.radius := by linarith [D.radius_ge]
      have ht := ih (A.erase i) (erase_ssubset hi) (h.subset (erase_subset _ _))
        (w i / (8 * D.radius)) (by positivity)
        (fun j hj => (le_div_iff₀' hr).mpr (h.below hi hmax j hj))
      have he : 4 * D.radius * (w i / (8 * D.radius)) = w i / 2 := by
        have hd : 0 < D.radius := by linarith [D.radius_ge]
        field_simp
        ring
      rw [he] at ht
      rw [← add_sum_erase _ f hi]
      refine (abs_add_le _ _).trans ?_
      linarith [h.small i hi, mul_le_mul_of_nonneg_left (hb i hi) D.radius_nonneg,
        mul_le_mul_of_nonneg_right D.radius_ge hp.le]
    · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty, abs_zero]
      exact mul_nonneg (by linarith [D.radius_nonneg]) hW

theorem tail_width (h : Spaced D A w f) {i : ι} (hi : i ∈ A)
    (hmax : ∀ j ∈ A, w j ≤ w i) : |∑ j ∈ A.erase i, f j| ≤ w i / 2 := by
  have hp := h.positive i hi
  have hd : 0 < D.radius := by linarith [D.radius_ge]
  have hr : 0 < 8 * D.radius := by positivity
  apply ((h.subset (erase_subset i A)).total_width (w i / (8 * D.radius)) (by positivity)
    (fun j hj => (le_div_iff₀' hr).mpr (h.below hi hmax j hj))).trans
  exact le_of_eq (by field_simp; ring)

theorem recover (h : Spaced D A w f) {δ : ℝ} (low : ∀ i ∈ A, δ ≤ w i / 4)
    (ht : |∑ i ∈ A, f i| ≤ δ) : ∀ i ∈ A, f i = 0 := by
  intro j hj
  by_contra hn
  let T := A.filter fun i => f i ≠ 0
  have hT : Spaced D T w f := h.subset (filter_subset _ _)
  obtain ⟨i, hi, hmax⟩ := exists_max_image T w ⟨j, mem_filter.mpr ⟨hj, hn⟩⟩
  have he : ∑ j ∈ T, f j = ∑ j ∈ A, f j := by
    apply sum_subset (filter_subset _ _)
    exact fun k hk hn => by_contra (fun hne => hn (mem_filter.mpr ⟨hk, hne⟩))
  have ht' : |f i + ∑ j ∈ T.erase i, f j| ≤ δ := by rw [add_sum_erase _ _ hi, he]; exact ht
  have hb := abs_sub (f i + ∑ j ∈ T.erase i, f j) (∑ j ∈ T.erase i, f j)
  rw [add_sub_cancel_right] at hb
  linarith [hT.positive i hi, hT.large i hi (mem_filter.mp hi).2,
    hT.tail_width hi hmax, low i (mem_filter.mp hi).1]

/-- The full row varies by less than the gap between translates of one
word. At the first differing site the tail cannot cancel a single step. -/
theorem decode (h : Spaced D A w f) {B L : ℕ} (hB : 0 < B) {x y : ℝ}
    (hsum : x - y = ∑ i ∈ A, f i)
    (hcode : wordCodeFin hB L x = wordCodeFin hB L y)
    (low : ∀ i ∈ A, 1 / (B : ℝ) ^ L ≤ w i / 4)
    (high : ∀ i ∈ A, 4 * D.radius * w i < 1 - 1 / (B : ℝ) ^ L) :
    ∀ i ∈ A, f i = 0 := by
  by_cases hn : A.Nonempty
  · obtain ⟨i, hi, hmax⟩ := exists_max_image A w hn
    have hclose := (h.total_width _ (h.positive i hi).le hmax).trans_lt (high i hi)
    rw [← hsum] at hclose
    obtain ⟨k, hk⟩ := wordCodeFin_periodic_target hB L x _ hcode
    obtain ⟨l, hl⟩ := wordCodeFin_periodic_target hB L y (wordCodeFin hB L y) rfl
    obtain rfl := periodic_index_eq_of_close zero_lt_one hk hl hclose
    apply h.recover low
    rw [← hsum]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact fun i hi => False.elim (hn ⟨i, hi⟩)

end Spaced

end LambertDigits.Resonance.Lattice.SplitPoisson
