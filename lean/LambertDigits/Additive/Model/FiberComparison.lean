import LambertDigits.Additive.Model.Definitions

/-! # Finite fiber comparisons and Lemma, (3.91)--(3.92)

The finite comparisons hold for arbitrary functions `ℕ → ℕ`.
Additivity is not used here. Nonnegativity enters precisely through
`source_le_height`: every source lies below its target height.
A lost empty cell requires a wild source for `w`; for unequal fiber
cardinalities, the union of the two images suffices.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- If the functions agree on good sources and a height belongs
to neither image of bad sources, their fibers are equal. -/
theorem H_eq_of_not_mem_bad_images (w f : ℕ → ℕ) (bad : ℕ → Prop)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ bad n → w n = f n)
    (N m : ℕ) (hm : m ≤ N)
    (hw : m ∉ ((Icc 1 N).filter bad).image (shift w))
    (hf : m ∉ ((Icc 1 N).filter bad).image (shift f)) :
    H w m = H f m := by
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨hn, heq⟩
    have hnpos := (mem_Icc.mp hn).1
    have hnN := ((mem_Icc.mp hn).2).trans hm
    have hgood : ¬ bad n := by
      intro hbad
      exact hw (mem_image.mpr
        ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hnpos, hnN⟩, hbad⟩, heq⟩)
    have hnwf := hagree n (by omega) hgood
    exact ⟨hn, by simpa only [shift, hnwf] using heq⟩
  · rintro ⟨hn, heq⟩
    have hnpos := (mem_Icc.mp hn).1
    have hnN := ((mem_Icc.mp hn).2).trans hm
    have hgood : ¬ bad n := by
      intro hbad
      exact hf (mem_image.mpr
        ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hnpos, hnN⟩, hbad⟩, heq⟩)
    have hnwf := hagree n (by omega) hgood
    exact ⟨hn, by simpa only [shift, hnwf] using heq⟩

/-- The number of differing fibers is at most twice the number
of bad sources in the same prefix. -/
theorem H_disagreement_card_le (w f : ℕ → ℕ) (bad : ℕ → Prop)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ bad n → w n = f n) (N : ℕ) :
    ((Icc 1 N).filter (fun m => H w m ≠ H f m)).card ≤
      2 * ((Icc 1 N).filter bad).card := by
  let B := (Icc 1 N).filter bad
  have hsub : (Icc 1 N).filter (fun m => H w m ≠ H f m) ⊆
      B.image (shift w) ∪ B.image (shift f) := by
    intro m hm
    obtain ⟨hmN, hne⟩ := mem_filter.mp hm
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    exact hne (H_eq_of_not_mem_bad_images w f bad hagree N m
      (mem_Icc.mp hmN).2 hnot.1 hnot.2)
  calc
    _ ≤ (B.image (shift w) ∪ B.image (shift f)).card :=
      card_le_card hsub
    _ ≤ (B.image (shift w)).card + (B.image (shift f)).card :=
      card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * ((Icc 1 N).filter bad).card := by dsimp [B]; omega

/-- Every empty cell of `f` lost for `w` lies in the image of a bad
source. The target set may be an arbitrary finite window. -/
theorem void_count_le_add_bad_count (w f : ℕ → ℕ) (bad : ℕ → Prop)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ bad n → w n = f n)
    (N : ℕ) (s : Finset ℕ) (hbound : ∀ m ∈ s, m ≤ N) :
    (s.filter (fun m => H f m = 0)).card ≤
      (s.filter (fun m => H w m = 0)).card + ((Icc 1 N).filter bad).card := by
  let B := (Icc 1 N).filter bad
  have hsub : s.filter (fun m => H f m = 0) ⊆
      s.filter (fun m => H w m = 0) ∪ B.image (shift w) := by
    intro m hm
    obtain ⟨hms, hfzero⟩ := mem_filter.mp hm
    by_cases hwzero : H w m = 0
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hms, hwzero⟩))
    · obtain ⟨n, hnpos, heq⟩ := (H_ne_zero_iff w m).mp hwzero
      have hnN : n ≤ N := by
        have hnm : n ≤ m := heq ▸ source_le_height w n
        exact hnm.trans (hbound m hms)
      have hbad : bad n := by
        by_contra hgood
        have hnwf := hagree n (by omega) hgood
        have hfsource : shift f n = m := by
          simpa only [shift, hnwf] using heq
        exact ((H_eq_zero_iff f m).mp hfzero) n hnpos hfsource
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hnpos, hnN⟩, hbad⟩, heq⟩))
  calc
    _ ≤ (s.filter (fun m => H w m = 0) ∪ B.image (shift w)).card :=
      card_le_card hsub
    _ ≤ (s.filter (fun m => H w m = 0)).card + (B.image (shift w)).card :=
      card_union_le _ _
    _ ≤ (s.filter (fun m => H w m = 0)).card + B.card :=
      Nat.add_le_add_left card_image_le _

/-- Wild-source counting at real scales, with the same error constant as in the paper. -/
theorem wild_prefix_count_le (P k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (LambertDigits.Arithmetic.Model.prefixCount (Wild P k) x : ℝ) ≤ x * Delta P k := by
  have hinterval : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  change (((Icc 1 ⌊x⌋₊).filter (Wild P k)).card : ℝ) ≤ x * Delta P k
  rw [hinterval]
  exact (LambertDigits.Binary.badType_prefix_count_le P k ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_right (Nat.floor_le hx) (LambertDigits.Binary.badTypeError_nonneg P k))

/-- (3.91) for arbitrary functions agreeing outside the wild sources.
In particular, no tameness assumption is required. -/
theorem Vdyadic_compare_of_agree_off_wild (w f : ℕ → ℕ) (P k : ℕ)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = f n)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (Vdyadic f Y : ℝ) - 2 * Y * Delta P k ≤ (Vdyadic w Y : ℝ) := by
  have hfinite := void_count_le_add_bad_count w f (Wild P k) hagree
    ⌊2 * Y⌋₊ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) (fun _ hm => (mem_Ioc.mp hm).2)
  have hdyadic (g : ℕ → ℕ) : Vdyadic g Y =
      ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m => H g m = 0)).card := by
    unfold Vdyadic LambertDigits.Arithmetic.Model.dyadicCount
    congr 1
    ext m
    simp only [mem_filter, mem_Ioc]
  have hreal : (Vdyadic f Y : ℝ) ≤ (Vdyadic w Y : ℝ) +
      (LambertDigits.Arithmetic.Model.prefixCount (Wild P k) (2 * Y) : ℝ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    rw [hdyadic f, hdyadic w]
    exact hfinite
  have hbad := wild_prefix_count_le P k (x := 2 * Y) (by linarith)
  linarith

/-- (3.92) for arbitrary functions agreeing outside the wild sources.
The two images of the wild sources account for the factor 2. -/
theorem H_disagreement_prefix_le (w f : ℕ → ℕ) (P k : ℕ)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = f n)
    {x : ℝ} (hx : 0 ≤ x) :
    (LambertDigits.Arithmetic.Model.prefixCount (fun m => H w m ≠ H f m) x : ℝ) ≤
      2 * x * Delta P k := by
  have hfinite := H_disagreement_card_le w f (Wild P k) hagree ⌊x⌋₊
  have hreal : (LambertDigits.Arithmetic.Model.prefixCount (fun m => H w m ≠ H f m) x : ℝ) ≤
      2 * (LambertDigits.Arithmetic.Model.prefixCount (Wild P k) x : ℝ) := by
    unfold LambertDigits.Arithmetic.Model.prefixCount
    exact_mod_cast hfinite
  have hbad := wild_prefix_count_le P k hx
  linarith

#print axioms H_disagreement_card_le
#print axioms void_count_le_add_bad_count
#print axioms wild_prefix_count_le
#print axioms Vdyadic_compare_of_agree_off_wild
#print axioms H_disagreement_prefix_le

end LambertDigits.Additive.Model
