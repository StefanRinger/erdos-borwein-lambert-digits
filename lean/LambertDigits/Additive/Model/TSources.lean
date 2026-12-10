import LambertDigits.Additive.Model.TDefinitions

/-! # Exact source balance for the first moment on T. -/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

theorem HT_eq_card_filter_sources (w : ℕ → ℕ) {N m : ℕ} (hm : m ≤ N) :
    HT w m = ((Icc 1 N).filter fun n => T n ∧ shift w n = m).card := by
  unfold HT
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  have hn := source_le_height w n
  constructor
  · rintro ⟨⟨h1, h2⟩, hT, heq⟩
    exact ⟨⟨h1, h2.trans hm⟩, hT, heq⟩
  · rintro ⟨⟨h1, _⟩, hT, heq⟩
    exact ⟨⟨h1, heq ▸ hn⟩, hT, heq⟩

theorem sum_HT_eq_card_sources (w : ℕ → ℕ) (N : ℕ) :
    (∑ m ∈ Icc 1 N, HT w m) =
      ((Icc 1 N).filter fun n => T n ∧ shift w n ≤ N).card := by
  let s := (Icc 1 N).filter fun n => T n ∧ shift w n ≤ N
  have he := card_eq_sum_card_fiberwise (s := s) (t := Icc 1 N)
    (f := shift w) (fun n hn => by
      have hh := mem_filter.mp hn
      exact mem_Icc.mpr ⟨height_pos w (mem_Icc.mp hh.1).1, hh.2.2⟩)
  calc
    (∑ m ∈ Icc 1 N, HT w m) =
        ∑ m ∈ Icc 1 N, (s.filter fun n => shift w n = m).card := by
      apply sum_congr rfl
      intro m hm
      rw [HT_eq_card_filter_sources w (mem_Icc.mp hm).2]
      congr 1
      ext n
      simp only [s, mem_filter]
      constructor
      · rintro ⟨hn, hT, heq⟩
        exact ⟨⟨hn, hT, heq.symm ▸ (mem_Icc.mp hm).2⟩, heq⟩
      · rintro ⟨⟨hn, hT, _⟩, heq⟩
        exact ⟨hn, hT, heq⟩
    _ = s.card := he.symm

theorem sum_HT_bounds_of_displacement (w : ℕ → ℕ) (N R : ℕ)
    (hR : ∀ n ∈ Icc 1 N, T n → w n ≤ R) :
    Tcount N ≤ (∑ m ∈ Icc 1 N, HT w m) + R ∧
      (∑ m ∈ Icc 1 N, HT w m) ≤ Tcount N := by
  rw [sum_HT_eq_card_sources]
  let s := (Icc 1 N).filter T
  let good := (Icc 1 N).filter fun n => T n ∧ shift w n ≤ N
  have hsub : s ⊆ good ∪ Ioc (N - R) N := by
    intro n hn
    obtain ⟨hnN, hT⟩ := mem_filter.mp hn
    by_cases hheight : shift w n ≤ N
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hnN, hT, hheight⟩))
    · have hw := hR n hnN hT
      have hnupper := (mem_Icc.mp hnN).2
      have hnpositive := (mem_Icc.mp hnN).1
      change ¬ n + w n ≤ N at hheight
      exact mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨by omega, hnupper⟩))
  constructor
  · change s.card ≤ good.card + R
    calc
      s.card ≤ (good ∪ Ioc (N - R) N).card := card_le_card hsub
      _ ≤ good.card + (Ioc (N - R) N).card := card_union_le _ _
      _ ≤ good.card + R := by simp only [Nat.card_Ioc]; omega
  · apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩

#print axioms sum_HT_eq_card_sources
#print axioms sum_HT_bounds_of_displacement

end LambertDigits.Additive.Model
