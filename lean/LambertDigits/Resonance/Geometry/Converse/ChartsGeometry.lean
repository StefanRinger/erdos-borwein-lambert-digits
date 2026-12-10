import LambertDigits.Resonance.Geometry.Converse.ChartsProtocol
import LambertDigits.Resonance.Geometry.Converse.TowerSums

/-! Geometry of the actual still hidden cards, with an exact set partition. -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

section Lists

variable {ι : Type*}

theorem pairwise_gap_from_index (height : ι → ℤ) (l : List ι) (k : ℕ)
    (hgap : l.Pairwise (fun c d => height d + (k : ℤ) + 1 ≤ height c))
    (i : ℕ) (hi : i < l.length) :
    ∀ n : ℕ, ∀ hn : i + n < l.length,
      height (l.get ⟨i + n, hn⟩) + ((k : ℤ) + 1) * n ≤ height (l.get ⟨i, hi⟩) := by
  intro n
  induction n with
  | zero => intro hn; simp
  | succ n ih =>
    intro hn
    have hn' : i + n < l.length := by omega
    have hprev := ih hn'
    have hstep := hgap.rel_get_of_lt (a := ⟨i + n, hn'⟩) (b := ⟨i + (n + 1), hn⟩)
      (show (⟨i + n, hn'⟩ : Fin l.length) < ⟨i + (n + 1), hn⟩ by simp)
    push_cast
    nlinarith

theorem remaining_height_le_current (height : ι → ℤ) (l : List ι) (k : ℕ)
    (hgap : l.Pairwise (fun c d => height d + (k : ℤ) + 1 ≤ height c))
    {i : ℕ} (hi : i < l.length) {c : ι} (hc : c ∈ l.drop i) :
    height c ≤ height (l.get ⟨i, hi⟩) := by
  obtain ⟨n, hn, he⟩ := List.mem_drop_iff_getElem.mp hc
  have hh := pairwise_gap_from_index height l k hgap i hi n (by omega)
  rw [List.get_eq_getElem, he] at hh
  have hnonneg : (0 : ℤ) ≤ ((k : ℤ) + 1) * n := by positivity
  omega

end Lists

section HiddenPartition

variable {J D : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
  {C : J → Type*} [∀ b, Fintype (C b)] [∀ b, DecidableEq (C b)]

def activeReserveCards (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    (i : ℕ) : Finset (Sigma C) :=
  univ.filter (fun v => (remainingSelected l i v.1).Nonempty ∧ v.2 ∈ reserve v.1)

theorem prefixClosedCards_mem_iff (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    (i : ℕ) (v : Sigma C) :
    v.2 ∈ prefixClosedCards l reserve i v.1 ↔
      v ∈ l.drop i ∨ v ∈ activeReserveCards l reserve i := by
  by_cases hne : (remainingSelected l i v.1).Nonempty
  · simp [prefixClosedCards, hne, activeReserveCards]
  · have hempty := not_nonempty_iff_eq_empty.mp hne
    have hnot : v ∉ l.drop i := by
      intro hv
      have := (mem_remainingSelected l i v.1 v.2).mpr hv
      simpa only [hempty, Finset.notMem_empty] using this
    simp [prefixClosedCards, hne, hnot, activeReserveCards]

theorem later_reserve_disjoint (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    (hreserve : ∀ b (c : C b), Sigma.mk b c ∈ l → c ∉ reserve b) (i : ℕ) :
    Disjoint (l.drop (i + 1)).toFinset (activeReserveCards l reserve i) := by
  apply disjoint_left.mpr
  intro v hv hr
  exact hreserve v.1 v.2 (List.mem_of_mem_drop (List.mem_toFinset.mp hv))
    (mem_filter.mp hr).2.2

/-- Exactly the hidden cards of the actual row-sum decomposition: the later
selected cards and the still retained reserves, restricted to that same row. -/
theorem towerHiddenCards_eq_later_union_reserve (owner : J → D)
    (l : List (Sigma C)) (reserve : ∀ b, Finset (C b)) (hnodup : l.Nodup)
    (hreserve : ∀ b (c : C b), Sigma.mk b c ∈ l → c ∉ reserve b)
    {i : ℕ} (hi : i < l.length) :
    towerHiddenCards C owner (prefixOpenedCards l reserve i) (l.get ⟨i, hi⟩) =
      towerRowCards C owner (owner (l.get ⟨i, hi⟩).1) ∩
        ((l.drop (i + 1)).toFinset ∪ activeReserveCards l reserve i) := by
  let cur := l.get ⟨i, hi⟩
  have hcur : cur ∉ l.drop (i + 1) := by
    intro hc
    have hh := earlier_not_remainingSelected l hnodup hi (Nat.lt_succ_self i)
      (show l.get ⟨i, hi⟩ = Sigma.mk cur.1 cur.2 from rfl)
    exact hh ((mem_remainingSelected l (i + 1) cur.1 cur.2).mpr hc)
  have hcurR : cur ∉ activeReserveCards l reserve i := by
    intro hr
    exact hreserve cur.1 cur.2 (l.get_mem ⟨i, hi⟩) (mem_filter.mp hr).2.2
  ext v
  simp only [towerHiddenCards, mem_erase, mem_sdiff, mem_inter, mem_union,
    List.mem_toFinset, towerOpenedCards, mem_filter, mem_univ, true_and]
  have hopen : v.2 ∉ prefixOpenedCards l reserve i v.1 ↔
      v ∈ l.drop i ∨ v ∈ activeReserveCards l reserve i := by
    simpa only [prefixOpenedCards, mem_sdiff, mem_univ, true_and, not_not] using
      prefixClosedCards_mem_iff l reserve i v
  rw [hopen, List.drop_eq_getElem_cons hi, List.mem_cons]
  simp only [towerRowCards, mem_filter, mem_univ, true_and]
  change (v ≠ cur ∧ owner v.1 = owner cur.1 ∧
      ((v = cur ∨ v ∈ l.drop (i + 1)) ∨ v ∈ activeReserveCards l reserve i)) ↔
    owner v.1 = owner cur.1 ∧
      (v ∈ l.drop (i + 1) ∨ v ∈ activeReserveCards l reserve i)
  constructor
  · rintro ⟨hne, hrow, (he | hlate) | hr⟩
    · exact (hne he).elim
    · exact ⟨hrow, Or.inl hlate⟩
    · exact ⟨hrow, Or.inr hr⟩
  · rintro ⟨hrow, hlate | hr⟩
    · refine ⟨?_, hrow, Or.inl (Or.inr hlate)⟩
      intro he; subst v; exact hcur hlate
    · refine ⟨?_, hrow, Or.inr hr⟩
      intro he; subst v; exact hcurR hr

theorem retained_reserve_height_le_current
    (height : Sigma C → ℤ) (l : List (Sigma C)) (reserve : ∀ b, Finset (C b)) (k H : ℕ)
    (hgap : l.Pairwise (fun c d => height d + (k : ℤ) + 1 ≤ height c))
    (hreserve : ∀ b (c d : C b), Sigma.mk b c ∈ l → d ∈ reserve b →
      height ⟨b, d⟩ ≤ height ⟨b, c⟩ - H)
    {i : ℕ} (hi : i < l.length) {v : Sigma C}
    (hv : v ∈ activeReserveCards l reserve i) :
    height v ≤ height (l.get ⟨i, hi⟩) - H := by
  obtain ⟨⟨c, hc⟩, hvres⟩ := (mem_filter.mp hv).2
  have hcl := (mem_remainingSelected l i v.1 c).mp hc
  have hlocal := hreserve v.1 c v.2 (List.mem_of_mem_drop hcl) hvres
  change height v ≤ height ⟨v.1, c⟩ - H at hlocal
  have hcur := remaining_height_le_current height l k hgap hi hcl
  omega

end HiddenPartition

section PaperGeometry

variable {C : ℤ → Type*} [∀ b, Fintype (C b)] [∀ b, DecidableEq (C b)]

theorem paper_free_card_height_bounds (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) (i : ℕ) (b : ℤ) {c : C b}
    (hc : c ∉ paperOpened B M q label H k L₀ τ i b) :
    b - 2 * (H : ℤ) ≤ q b c ∧ q b c ≤ b + H := by
  let l := orderedPaperCards B M q label H k L₀ τ
  let reserve := fun b => keptReserveCards (M b) (q b) (label b) b H k L₀ (τ b)
  have hclosed : c ∈ prefixClosedCards l reserve i b := by
    simpa only [paperOpened, prefixOpenedCards, mem_sdiff, mem_univ, true_and, not_not] using hc
  by_cases hne : (remainingSelected l i b).Nonempty
  · rw [prefixClosedCards, if_pos hne] at hclosed
    rcases mem_union.mp hclosed with hs | hr
    · have hmem := List.mem_of_mem_drop ((mem_remainingSelected l i b c).mp hs)
      have hsel := ((orderedPaperCards_mem B M q label H k L₀ τ).mp hmem).2
      have hb := selectedCards_height_bounds (M b) (q b) (label b) b H k L₀ (τ b) hsel
      have hH : (0 : ℤ) ≤ H := by positivity
      have hk : (0 : ℤ) ≤ k := by positivity
      omega
    · dsimp only [reserve, keptReserveCards] at hr
      split_ifs at hr with hsel
      · have hb := mem_Ico.mp (mem_filter.mp hr).2
        have hH : (0 : ℤ) ≤ H := by positivity
        exact ⟨hb.1, by omega⟩
      · simp at hr
  · simp [prefixClosedCards, hne] at hclosed

theorem paper_later_selected_stride (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) (hgrid : ∀ b ∈ B, (H : ℤ) ∣ b)
    (i : ℕ) (hi : i < (orderedPaperCards B M q label H k L₀ τ).length)
    (n : ℕ) (hn : i + (n + 1) < (orderedPaperCards B M q label H k L₀ τ).length) :
    cardHeight q ((orderedPaperCards B M q label H k L₀ τ).get ⟨i + (n + 1), hn⟩) ≤
      cardHeight q ((orderedPaperCards B M q label H k L₀ τ).get ⟨i, hi⟩) -
        (k + 1 : ℕ) * (n + 1 : ℕ) := by
  have hh := pairwise_gap_from_index (cardHeight q) _ k
    (orderedPaperCards_pairwise_gap B M q label H k L₀ τ hgrid) i hi (n + 1) hn
  push_cast at hh ⊢
  omega

end PaperGeometry

#print axioms towerHiddenCards_eq_later_union_reserve
#print axioms retained_reserve_height_le_current
#print axioms paper_free_card_height_bounds
#print axioms paper_later_selected_stride

end LambertDigits.Resonance.Geometry.Converse
