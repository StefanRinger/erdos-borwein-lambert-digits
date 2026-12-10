import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceLowerBounds

/-! # Finite passage from the dilation average to prefix pairs -/
noncomputable section
open LambertDigits.NumberFields.Galois
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem collisionCount_le_prefix_difference (r R γ : ℕ) (Y u X : ℝ)
    (hY : 0 ≤ Y) (hYu : Y ≤ u) (huX : 2 * u ≤ X) :
    (d.collisionCount r R γ u : ℝ) ≤
      (d.cumulativePairs r R γ X : ℝ) - d.cumulativePairs r R γ Y := by
  let pref (v : ℝ) := ((Icc 1 ⌊v⌋₊).product (Icc 1 ⌊v⌋₊)).filter
    (fun nn => d.IsClassPair r R γ nn.1 nn.2)
  let pair := ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).product (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).filter
    (fun nn => d.IsClassPair r R γ nn.1 nn.2)
  have hYX : Y ≤ X := by linarith
  have hpref : pref Y ⊆ pref X := by
    intro nn hn
    obtain ⟨hmem, hp⟩ := mem_filter.mp hn
    obtain ⟨hn, hm⟩ := mem_product.mp hmem
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.floor_mono hYX)⟩,
        mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans (Nat.floor_mono hYX)⟩⟩, hp⟩
  have hpair : pair ⊆ pref X \ pref Y := by
    intro nn hn
    obtain ⟨hmem, hp⟩ := mem_filter.mp hn
    obtain ⟨hn, hm⟩ := mem_product.mp hmem
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hn
    obtain ⟨hmlo, hmhi⟩ := mem_Ioc.mp hm
    apply mem_sdiff.mpr
    constructor
    · exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega, hnhi.trans (Nat.floor_mono huX)⟩,
          mem_Icc.mpr ⟨by omega, hmhi.trans (Nat.floor_mono huX)⟩⟩, hp⟩
    · intro hbad
      have hlo := (mem_Icc.mp (mem_product.mp (mem_filter.mp hbad).1).1).2
      have hfloor := Nat.floor_mono hYu
      omega
  have hc := Finset.card_le_card hpair
  have he := Finset.card_sdiff_add_card_eq_card hpref
  have hn : pair.card + (pref Y).card ≤ (pref X).card := by omega
  have hh : (pair.card : ℝ) + (pref Y).card ≤ (pref X).card := by exact_mod_cast hn
  change (pair.card : ℝ) ≤ (pref X).card - (pref Y).card
  linarith

theorem collision_le_prefix_difference (r R γ : ℕ) (Y u X : ℝ)
    (hY : 0 < Y) (hYu : Y ≤ u) (huX : 2 * u ≤ X) :
    d.collision r R γ u ≤
      ((d.cumulativePairs r R γ X : ℝ) - d.cumulativePairs r R γ Y) / Y := by
  calc
    _ ≤ (d.collisionCount r R γ u : ℝ) / Y :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hY hYu
    _ ≤ _ := div_le_div_of_nonneg_right
      (collisionCount_le_prefix_difference d r R γ Y u X hY.le hYu huX) hY.le

/-- Every interval appearing in the near mean is disjoint from the original
prefix and lies in the same enlarged prefix. No error term is needed. -/
theorem collisionMean_le_prefix_difference (r R γ : ℕ) (η Y : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hY : 0 < Y) :
    d.collisionMean r R γ η Y ≤
      ((d.cumulativePairs r R γ (2 * Y / (1 - η)) : ℝ) -
        d.cumulativePairs r R γ Y) / Y := by
  have hden : 0 < 1 - η := by linarith
  have hM : (0 : ℝ) < (words Y η).card := by
    exact_mod_cast M_pos Y hη hη1.le
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ q ∈ words Y η,
        ((d.cumulativePairs r R γ (2 * Y / (1 - η)) : ℝ) -
          d.cumulativePairs r R γ Y) / Y := by
      apply sum_le_sum
      intro q hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast dilations_pos hq
      have hqD : (q : ℝ) ≤ D Y := by exact_mod_cast dilations_le hq
      have hqlo : (1 - η) * (D Y : ℝ) < q := dilations_restricted hq
      have hYu : Y ≤ (D Y : ℝ) * Y / q := by
        apply (le_div_iff₀ hq0).mpr
        nlinarith
      have hu : (D Y : ℝ) * Y / q ≤ Y / (1 - η) := by
        apply (div_le_div_iff₀ hq0 hden).mpr
        nlinarith
      apply collision_le_prefix_difference d r R γ Y _ _ hY hYu
      have halg : 2 * (Y / (1 - η)) = 2 * Y / (1 - η) := by ring
      rw [← halg]
      linarith
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
