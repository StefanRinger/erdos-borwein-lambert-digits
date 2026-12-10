import LambertDigits.Resonance.Geometry.Converse.ChartsSelection

/-! Actual order across the paper's cells, including the guard at cell boundaries. -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [DecidableEq ι]

theorem selectedCards_height_bounds (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) {c : ι}
    (hc : c ∈ selectedCards M q label b H k L₀ τ) :
    b ≤ q c ∧ q c + (k : ℤ) + 1 ≤ b + H := by
  obtain ⟨i, hi, hcmin⟩ := selectedCards_spec M q label b H k L₀ τ hc
  have hcb := (mem_filter.mp hcmin.1).2
  refine ⟨?_, paperBottom_upper_guard hi hcb⟩
  exact_mod_cast (paperBottom_mem_bounds hi hcb).1

theorem selectedCards_disjoint_reserve (M : Finset ι) (q : ι → ℤ) (label : ι → ℕ)
    (b : ℤ) (H k L₀ : ℕ) (τ : ℝ) :
    Disjoint (selectedCards M q label b H k L₀ τ)
      (keptReserveCards M q label b H k L₀ τ) := by
  apply disjoint_left.mpr
  intro c hc hd
  have hs : (selectedCards M q label b H k L₀ τ).Nonempty := ⟨c, hc⟩
  rw [keptReserveCards, if_pos hs] at hd
  have hlo := (selectedCards_height_bounds M q label b H k L₀ τ hc).1
  have hhi := (mem_Ico.mp (mem_filter.mp hd).2).2
  have hH : (0 : ℤ) ≤ H := by positivity
  omega

theorem paper_grid_cell_separation {b₁ b₂ : ℤ} {H : ℕ}
    (h₁ : (H : ℤ) ∣ b₁) (h₂ : (H : ℤ) ∣ b₂) (hlt : b₁ < b₂) :
    b₁ + H ≤ b₂ := by
  have hh := Int.le_of_dvd (sub_pos.mpr hlt) (dvd_sub h₂ h₁)
  omega

section DependentCells

variable {C : ℤ → Type*} [∀ b, DecidableEq (C b)]

/-- Each occurrence carries its cell and its individual card, including repeated heights. -/
def orderedPaperCards (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) : List (Sigma C) :=
  (B.sort (· ≥ ·)).flatMap fun b =>
    (selectedList (M b) (q b) (label b) b H k L₀ (τ b)).map (Sigma.mk b)

def cardHeight (q : ∀ b, C b → ℤ) (c : Sigma C) : ℤ := q c.1 c.2

theorem orderedPaperCards_mem (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) {b : ℤ} {c : C b} :
    Sigma.mk b c ∈ orderedPaperCards B M q label H k L₀ τ ↔
      b ∈ B ∧ c ∈ selectedCards (M b) (q b) (label b) b H k L₀ (τ b) := by
  simp only [orderedPaperCards, List.mem_flatMap, mem_sort, List.mem_map]
  constructor
  · rintro ⟨d, hd, e, he, hde⟩
    cases hde
    exact ⟨hd, by simpa only [← selectedList_toFinset, List.mem_toFinset] using he⟩
  · rintro ⟨hb, hc⟩
    refine ⟨b, hb, c, ?_, rfl⟩
    simpa only [← selectedList_toFinset, List.mem_toFinset] using hc

theorem orderedPaperCards_length (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) :
    (orderedPaperCards B M q label H k L₀ τ).length =
      ∑ b ∈ B, paperCellPivotCount (M b) (q b) b H k L₀ (τ b) := by
  simp only [orderedPaperCards, List.length_flatMap, List.length_map, selectedList_length]
  rw [← List.sum_toFinset _ (B.sort_nodup (· ≥ ·)), sort_toFinset]

theorem orderedPaperCards_pairwise_gap (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ)
    (hgrid : ∀ b ∈ B, (H : ℤ) ∣ b) :
    (orderedPaperCards B M q label H k L₀ τ).Pairwise
      (fun c d => cardHeight q d + (k : ℤ) + 1 ≤ cardHeight q c) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro b hb
    apply List.pairwise_map.mpr
    exact selectedList_pairwise_gap (M b) (q b) (label b) b H k L₀ (τ b)
  · apply (B.sortedGT_sort).pairwise.imp_of_mem
    intro b₁ b₂ hb₁ hb₂ hlt c hc d hd
    obtain ⟨c', hc', hce⟩ := List.mem_map.mp hc
    obtain ⟨d', hd', hde⟩ := List.mem_map.mp hd
    subst c
    subst d
    have hcsel : c' ∈ selectedCards (M b₁) (q b₁) (label b₁) b₁ H k L₀ (τ b₁) := by
      simpa only [← selectedList_toFinset, List.mem_toFinset] using hc'
    have hdsel : d' ∈ selectedCards (M b₂) (q b₂) (label b₂) b₂ H k L₀ (τ b₂) := by
      simpa only [← selectedList_toFinset, List.mem_toFinset] using hd'
    have hsep := paper_grid_cell_separation
      (hgrid b₂ (by simpa only [mem_sort] using hb₂))
      (hgrid b₁ (by simpa only [mem_sort] using hb₁)) hlt
    have hclo := (selectedCards_height_bounds (M b₁) (q b₁) (label b₁) b₁ H k L₀ (τ b₁) hcsel).1
    have hdhi := (selectedCards_height_bounds (M b₂) (q b₂) (label b₂) b₂ H k L₀ (τ b₂) hdsel).2
    exact hdhi.trans (hsep.trans hclo)

theorem orderedPaperCards_nodup (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) (hgrid : ∀ b ∈ B, (H : ℤ) ∣ b) :
    (orderedPaperCards B M q label H k L₀ τ).Nodup := by
  apply (orderedPaperCards_pairwise_gap B M q label H k L₀ τ hgrid).imp
  intro c d hgap heq
  subst d
  have hk : (0 : ℤ) ≤ k := by positivity
  omega

theorem orderedPaperCards_stride (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) (hgrid : ∀ b ∈ B, (H : ℤ) ∣ b)
    (h₀ : 0 < (orderedPaperCards B M q label H k L₀ τ).length) :
    ∀ n : ℕ, ∀ hn : n < (orderedPaperCards B M q label H k L₀ τ).length,
      cardHeight q ((orderedPaperCards B M q label H k L₀ τ).get ⟨n, hn⟩) +
        ((k : ℤ) + 1) * n ≤
      cardHeight q ((orderedPaperCards B M q label H k L₀ τ).get ⟨0, h₀⟩) :=
  pairwise_gap_stride (cardHeight q) _ k
    (orderedPaperCards_pairwise_gap B M q label H k L₀ τ hgrid) h₀

end DependentCells

#print axioms selectedCards_disjoint_reserve
#print axioms orderedPaperCards_length
#print axioms orderedPaperCards_nodup
#print axioms orderedPaperCards_stride

end LambertDigits.Resonance.Geometry.Converse
