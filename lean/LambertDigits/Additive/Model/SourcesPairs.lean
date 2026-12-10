import LambertDigits.Additive.Model.Definitions
import LambertDigits.Poisson.Hits.PairsSymmetry

/-! # Elementary source balance and ordered pairs for Corollary.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

theorem H_eq_card_filter_sources (w : ℕ → ℕ) {N m : ℕ} (hm : m ≤ N) :
    H w m = ((Icc 1 N).filter (fun n => shift w n = m)).card := by
  unfold H
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  have hn := source_le_height w n
  constructor
  · rintro ⟨⟨h1, h2⟩, heq⟩
    exact ⟨⟨h1, h2.trans hm⟩, heq⟩
  · rintro ⟨⟨h1, _⟩, heq⟩
    exact ⟨⟨h1, heq ▸ hn⟩, heq⟩

theorem sum_H_eq_card_sources (w : ℕ → ℕ) (N : ℕ) :
    (∑ m ∈ Icc 1 N, H w m) =
      ((Icc 1 N).filter (fun n => shift w n ≤ N)).card := by
  let s := (Icc 1 N).filter (fun n => shift w n ≤ N)
  have he := card_eq_sum_card_fiberwise (s := s) (t := Icc 1 N)
    (f := shift w) (fun n hn => by
      have hh := mem_filter.mp hn
      exact mem_Icc.mpr ⟨height_pos w (mem_Icc.mp hh.1).1, hh.2⟩)
  calc
    _ = ∑ m ∈ Icc 1 N, (s.filter (fun n => shift w n = m)).card := by
      apply sum_congr rfl
      intro m hm
      rw [H_eq_card_filter_sources w (mem_Icc.mp hm).2]
      congr 1
      ext n
      simp only [s, mem_filter]
      constructor
      · rintro ⟨hn, heq⟩
        exact ⟨⟨hn, heq.symm ▸ (mem_Icc.mp hm).2⟩, heq⟩
      · rintro ⟨⟨hn, _⟩, heq⟩
        exact ⟨hn, heq⟩
    _ = s.card := he.symm

/-- Nonrepeated sources inject into represented heights. No least source
is selected; injectivity follows directly from the order of the sources. -/
theorem sum_H_le_nonvalues_add_repeats (w : ℕ → ℕ) (N : ℕ) :
    (∑ m ∈ Icc 1 N, (H w m : ℝ)) ≤ (N : ℝ) - (V w (N : ℝ) : ℝ) +
      (repeatedSources w (N : ℝ) : ℝ) := by
  let rep : ℕ → Prop := fun n => ∃ n' : ℕ, 1 ≤ n' ∧ n' < n ∧
    shift w n' = shift w n
  let s := (Icc 1 N).filter (fun n => shift w n ≤ N)
  let targets := (Icc 1 N).filter (fun m => H w m ≠ 0)
  have hnonrep : (s.filter (fun n => ¬ rep n)).card ≤ targets.card := by
    apply card_le_card_of_injOn (shift w)
    · intro n hn
      have hns := mem_filter.mp (mem_filter.mp hn).1
      have hnpos := (mem_Icc.mp hns.1).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨height_pos w hnpos, hns.2⟩,
        (H_ne_zero_iff w (shift w n)).mpr ⟨n, hnpos, rfl⟩⟩
    · intro n hn m hm heq
      have hnfree := (mem_filter.mp hn).2
      have hmfree := (mem_filter.mp hm).2
      have hnpos := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hmpos := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hmfree ⟨n, hnpos, hlt, heq⟩
      · exact hnfree ⟨m, hmpos, hlt, heq.symm⟩
  have hrep : (s.filter rep).card ≤ ((Icc 1 N).filter rep).card := by
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
  have hsplit := card_filter_add_card_filter_not (s := s) rep
  have htotal : s.card ≤ targets.card + ((Icc 1 N).filter rep).card := by omega
  have htotalR : (s.card : ℝ) ≤ (targets.card : ℝ) + (((Icc 1 N).filter rep).card : ℝ) := by
    exact_mod_cast htotal
  have hH : (∑ m ∈ Icc 1 N, (H w m : ℝ)) = (s.card : ℝ) := by
    exact_mod_cast sum_H_eq_card_sources w N
  have hV : V w (N : ℝ) = ((Icc 1 N).filter (fun m => H w m = 0)).card := by
    unfold V LambertDigits.Arithmetic.Model.prefixCount
    rw [Nat.floor_natCast]
    congr 1
    ext m
    simp only [mem_filter]
  have hRepeat : repeatedSources w (N : ℝ) = ((Icc 1 N).filter rep).card := by
    simp only [repeatedSources, LambertDigits.Arithmetic.Model.prefixCount, Nat.floor_natCast, rep]
  have htargetsN : ((Icc 1 N).filter (fun m => H w m = 0)).card + targets.card = N := by
    simpa only [targets, Nat.card_Icc, Nat.add_sub_cancel_right] using
      card_filter_add_card_filter_not (s := Icc 1 N) (fun m => H w m = 0)
  have htargetsR : (((Icc 1 N).filter (fun m => H w m = 0)).card : ℝ) +
      (targets.card : ℝ) = (N : ℝ) := by exact_mod_cast htargetsN
  rw [hH, hV, hRepeat]
  linarith

/-- Every repeated source occurs as the second coordinate of an unordered
collision. The existing symmetry theorem gives the exact factor two. -/
theorem two_repeats_le_G (w : ℕ → ℕ) (N : ℕ) :
    2 * repeatedSources w (N : ℝ) ≤ G w N := by
  let rep : ℕ → Prop := fun n => ∃ n' : ℕ, 1 ≤ n' ∧ n' < n ∧
    shift w n' = shift w n
  let U := ((Icc 1 N) ×ˢ (Icc 1 N)).filter
    (fun p => p.1 < p.2 ∧ shift w p.1 = shift w p.2)
  have himage : (Icc 1 N).filter rep = U.image Prod.snd := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnN, a, ha, han, heq⟩ := mem_filter.mp hn
      have hnupper := (mem_Icc.mp hnN).2
      apply mem_image.mpr
      refine ⟨(a, n), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr ⟨ha, by omega⟩, hnN⟩, han, heq⟩
    · intro hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨hpS, hporder, hpeq⟩ := mem_filter.mp hp
      have hp1 := (mem_product.mp hpS).1
      have hp2 := (mem_product.mp hpS).2
      exact mem_filter.mpr ⟨hp2, p.1, (mem_Icc.mp hp1).1, hporder, hpeq⟩
  have hRepeat : repeatedSources w (N : ℝ) = ((Icc 1 N).filter rep).card := by
    simp only [repeatedSources, LambertDigits.Arithmetic.Model.prefixCount, Nat.floor_natCast, rep]
  have hG : G w N = ((Icc 1 N).offDiag.filter
      (fun p => shift w p.1 = shift w p.2)).card := by
    unfold G
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_offDiag]
    tauto
  have hsym := LambertDigits.Poisson.Hits.symmetric_source_pairs_factor_two (Icc 1 N)
    (fun a b => shift w a = shift w b) (fun _ _ h => h.symm)
  calc
    2 * repeatedSources w (N : ℝ) = 2 * (U.image Prod.snd).card := by
      rw [hRepeat, himage]
    _ ≤ 2 * U.card := Nat.mul_le_mul_left 2 card_image_le
    _ = G w N := by
      rw [hG]
      symm
      dsimp only [U]
      convert hsym using 1 <;> congr

#print axioms sum_H_eq_card_sources
#print axioms sum_H_le_nonvalues_add_repeats
#print axioms two_repeats_le_G

end LambertDigits.Additive.Model
