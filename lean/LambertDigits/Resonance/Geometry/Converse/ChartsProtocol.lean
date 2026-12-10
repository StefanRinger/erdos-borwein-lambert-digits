import LambertDigits.Resonance.Geometry.Converse.ChartsOrder

/-!
# The actual revealing protocol

At stage i, a cell keeps its remaining selected cards and its reserve hidden.
As soon as its last selected card has been processed, the reserve is opened.
The definitions involve individual cards; equal heights cause no identification.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

section Protocol

variable {J : Type*} [DecidableEq J] {C : J → Type*}
  [∀ b, Fintype (C b)] [∀ b, DecidableEq (C b)]

def remainingSelected (l : List (Sigma C)) (i : ℕ) (b : J) : Finset (C b) :=
  univ.filter (fun c => Sigma.mk b c ∈ l.drop i)

def prefixClosedCards (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    (i : ℕ) (b : J) : Finset (C b) :=
  if (remainingSelected l i b).Nonempty then remainingSelected l i b ∪ reserve b else ∅

def prefixOpenedCards (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    (i : ℕ) (b : J) : Finset (C b) :=
  univ \ prefixClosedCards l reserve i b

@[simp] theorem mem_remainingSelected (l : List (Sigma C)) (i : ℕ) (b : J) (c : C b) :
    c ∈ remainingSelected l i b ↔ Sigma.mk b c ∈ l.drop i := by
  simp [remainingSelected]

theorem remainingSelected_antitone (l : List (Sigma C)) {i j : ℕ} (hij : i ≤ j) (b : J) :
    remainingSelected l j b ⊆ remainingSelected l i b := by
  intro c hc
  simp only [mem_remainingSelected] at hc ⊢
  exact List.drop_subset_drop_left l hij hc

theorem prefixClosedCards_antitone (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i j : ℕ} (hij : i ≤ j) (b : J) :
    prefixClosedCards l reserve j b ⊆ prefixClosedCards l reserve i b := by
  intro c hc
  by_cases hj : (remainingSelected l j b).Nonempty
  · have hi := hj.mono (remainingSelected_antitone l hij b)
    simp only [prefixClosedCards, if_pos hj, if_pos hi, mem_union] at hc ⊢
    exact hc.imp (fun h => remainingSelected_antitone l hij b h) id
  · simp [prefixClosedCards, hj] at hc

theorem prefixOpenedCards_monotone (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i j : ℕ} (hij : i ≤ j) (b : J) :
    prefixOpenedCards l reserve i b ⊆ prefixOpenedCards l reserve j b := by
  intro c hc
  simp only [prefixOpenedCards, mem_sdiff, mem_univ, true_and] at hc ⊢
  exact fun h => hc (prefixClosedCards_antitone l reserve hij b h)

theorem current_mem_remainingSelected (l : List (Sigma C)) {i : ℕ} (hi : i < l.length)
    {b : J} {c : C b} (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) :
    c ∈ remainingSelected l i b := by
  rw [mem_remainingSelected]
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨0, by omega, ?_⟩
  simpa only [Nat.add_zero, List.get_eq_getElem] using hc

theorem current_not_opened (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i : ℕ} (hi : i < l.length) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) :
    c ∉ prefixOpenedCards l reserve i b := by
  have hcur := current_mem_remainingSelected l hi hc
  have hne : (remainingSelected l i b).Nonempty := ⟨c, hcur⟩
  simp only [prefixOpenedCards, prefixClosedCards, if_pos hne, mem_sdiff, mem_univ,
    true_and, mem_union, not_or, not_and_or, not_not]
  exact Or.inl hcur

theorem active_reserve_not_opened (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i : ℕ} (hi : i < l.length) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) {d : C b} (hd : d ∈ reserve b) :
    d ∉ prefixOpenedCards l reserve i b := by
  have hne : (remainingSelected l i b).Nonempty :=
    ⟨c, current_mem_remainingSelected l hi hc⟩
  simp only [prefixOpenedCards, prefixClosedCards, if_pos hne, mem_sdiff, mem_univ,
    true_and, mem_union, not_or, not_and_or, not_not]
  exact Or.inr hd

theorem earlier_not_remainingSelected (l : List (Sigma C)) (hnodup : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hij : i < j) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) : c ∉ remainingSelected l j b := by
  intro hmem
  obtain ⟨n, hn, he⟩ := List.mem_drop_iff_getElem.mp ((mem_remainingSelected l j b c).mp hmem)
  have heq : l[i]'hi = l[j + n]'(by omega) := by
    exact hc.trans he.symm
  have := (List.getElem_inj hnodup).mp heq
  omega

theorem earlier_mem_opened (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    (hnodup : l.Nodup)
    (hreserve : ∀ b (c : C b), Sigma.mk b c ∈ l → c ∉ reserve b)
    {i j : ℕ} (hi : i < l.length) (hij : i < j) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) :
    c ∈ prefixOpenedCards l reserve j b := by
  have hnot := earlier_not_remainingSelected l hnodup hi hij hc
  have hnr := hreserve b c (hc ▸ l.get_mem ⟨i, hi⟩)
  simp only [prefixOpenedCards, mem_sdiff, mem_univ, true_and]
  by_cases hne : (remainingSelected l j b).Nonempty
  · simpa only [prefixClosedCards, if_pos hne, mem_union, not_or] using And.intro hnot hnr
  · simp [prefixClosedCards, hne]

theorem active_reserve_subset_free (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i : ℕ} (hi : i < l.length) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) :
    reserve b ⊆ univ \ prefixOpenedCards l reserve i b := by
  intro d hd
  exact mem_sdiff.mpr ⟨mem_univ _, active_reserve_not_opened l reserve hi hc hd⟩

theorem active_free_card_ge (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i : ℕ} (hi : i < l.length) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) {τ : ℝ} (hτ : τ ≤ ((reserve b).card : ℝ)) :
    τ ≤ ((univ \ prefixOpenedCards l reserve i b).card : ℝ) :=
  hτ.trans (by exact_mod_cast card_le_card (active_reserve_subset_free l reserve hi hc))

theorem availableLabels_card_eq_free {b : J} (s : Finset (C b)) (σ : Equiv.Perm (C b)) :
    (LambertDigits.Digits.Foundation.PoissonCells.availableLabels s σ).card = (univ \ s).card := by
  rw [LambertDigits.Digits.Foundation.PoissonCells.card_availableLabels, card_sdiff_of_subset (subset_univ _), card_univ]

theorem active_availableLabels_card_ge (l : List (Sigma C)) (reserve : ∀ b, Finset (C b))
    {i : ℕ} (hi : i < l.length) {b : J} {c : C b}
    (hc : l.get ⟨i, hi⟩ = Sigma.mk b c) {τ : ℝ} (hτ : τ ≤ ((reserve b).card : ℝ))
    (σ : Equiv.Perm (C b)) :
    τ ≤ ((LambertDigits.Digits.Foundation.PoissonCells.availableLabels (prefixOpenedCards l reserve i b) σ).card : ℝ) := by
  rw [availableLabels_card_eq_free]
  exact active_free_card_ge l reserve hi hc hτ

end Protocol

section PaperProtocol

variable {C : ℤ → Type*} [∀ b, Fintype (C b)] [∀ b, DecidableEq (C b)]

def paperOpened (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) (i : ℕ) (b : ℤ) : Finset (C b) :=
  prefixOpenedCards (orderedPaperCards B M q label H k L₀ τ)
    (fun b => keptReserveCards (M b) (q b) (label b) b H k L₀ (τ b)) i b

theorem paperOpened_monotone (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) {i j : ℕ} (hij : i ≤ j) (b : ℤ) :
    paperOpened B M q label H k L₀ τ i b ⊆ paperOpened B M q label H k L₀ τ j b :=
  prefixOpenedCards_monotone _ _ hij b

theorem paper_current_not_opened (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) {i : ℕ}
    (hi : i < (orderedPaperCards B M q label H k L₀ τ).length) {b : ℤ} {c : C b}
    (hc : (orderedPaperCards B M q label H k L₀ τ).get ⟨i, hi⟩ = Sigma.mk b c) :
    c ∉ paperOpened B M q label H k L₀ τ i b :=
  current_not_opened _ _ hi hc

theorem paper_earlier_mem_opened (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) (hgrid : ∀ b ∈ B, (H : ℤ) ∣ b) {i j : ℕ}
    (hi : i < (orderedPaperCards B M q label H k L₀ τ).length) (hij : i < j)
    {b : ℤ} {c : C b}
    (hc : (orderedPaperCards B M q label H k L₀ τ).get ⟨i, hi⟩ = Sigma.mk b c) :
    c ∈ paperOpened B M q label H k L₀ τ j b := by
  apply earlier_mem_opened _ _ (orderedPaperCards_nodup B M q label H k L₀ τ hgrid) _ hi hij hc
  intro d e he
  have hesel := ((orderedPaperCards_mem B M q label H k L₀ τ).mp he).2
  exact fun heres => disjoint_left.mp (selectedCards_disjoint_reserve
    (M d) (q d) (label d) d H k L₀ (τ d)) hesel heres

theorem paper_active_reserve_not_opened (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) {i : ℕ}
    (hi : i < (orderedPaperCards B M q label H k L₀ τ).length) {b : ℤ} {c d : C b}
    (hc : (orderedPaperCards B M q label H k L₀ τ).get ⟨i, hi⟩ = Sigma.mk b c)
    (hd : d ∈ keptReserveCards (M b) (q b) (label b) b H k L₀ (τ b)) :
    d ∉ paperOpened B M q label H k L₀ τ i b :=
  active_reserve_not_opened _ _ hi hc hd

theorem paper_active_free_card_ge (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) {i : ℕ}
    (hi : i < (orderedPaperCards B M q label H k L₀ τ).length) {b : ℤ} {c : C b}
    (hc : (orderedPaperCards B M q label H k L₀ τ).get ⟨i, hi⟩ = Sigma.mk b c) :
    τ b ≤ ((univ \ paperOpened B M q label H k L₀ τ i b).card : ℝ) := by
  have hmem := hc ▸ (orderedPaperCards B M q label H k L₀ τ).get_mem ⟨i, hi⟩
  have hsel := ((orderedPaperCards_mem B M q label H k L₀ τ).mp hmem).2
  exact active_free_card_ge _ _ hi hc
    (keptReserveCards_card_ge (M b) (q b) (label b) b H k L₀ (τ b) ⟨c, hsel⟩)

theorem paper_active_availableLabels_card_ge (B : Finset ℤ) (M : ∀ b, Finset (C b))
    (q : ∀ b, C b → ℤ) (label : ∀ b, C b → ℕ)
    (H k L₀ : ℕ) (τ : ℤ → ℝ) {i : ℕ}
    (hi : i < (orderedPaperCards B M q label H k L₀ τ).length) {b : ℤ} {c : C b}
    (hc : (orderedPaperCards B M q label H k L₀ τ).get ⟨i, hi⟩ = Sigma.mk b c)
    (σ : Equiv.Perm (C b)) :
    τ b ≤ ((LambertDigits.Digits.Foundation.PoissonCells.availableLabels (paperOpened B M q label H k L₀ τ i b) σ).card : ℝ) := by
  rw [availableLabels_card_eq_free]
  exact paper_active_free_card_ge B M q label H k L₀ τ hi hc

end PaperProtocol

#print axioms paperOpened_monotone
#print axioms paper_current_not_opened
#print axioms paper_earlier_mem_opened
#print axioms paper_active_reserve_not_opened
#print axioms paper_active_availableLabels_card_ge

end LambertDigits.Resonance.Geometry.Converse
