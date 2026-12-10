import LambertDigits.MultiValue.Model.Exponential.RealTower
import LambertDigits.MultiValue.Model.Exponential.CardGeometry
import LambertDigits.Resonance.Geometry.Converse.IntervalTower

/-! # Finite word atoms for full-card towers

the row target, exact opened contribution and actual
hidden tail are assembled on the same prefix class. A coefficient count
on the complete site interval is used only after the target has confined
the pivot to one short interval. The full Poisson exchange constant is
proved here, including zero means in nonpivot classes.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (A : κ → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

def realRowWordTarget {B : ℕ} (hB : 0 < B) (wordLength : ℕ)
    (owner : κ → D) (a : ℝ) (size : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (outer γ : D → ℝ) (word : D → Fin (B ^ wordLength))
    (σ : CellPermutations A) : Prop :=
  ∀ d, wordCodeFin hB wordLength (realTowerRowValue A owner a size ρ outer γ σ d) = word d

/-- The actual target-compatible placements lie in one coefficient
interval. The counting hypothesis concerns all sites, before restriction
to the still free sites or to an outside-count vector. -/
theorem real_targetPotentialPlaces_card_le_word
    {B : ℕ} (hB : 0 < B) (wordLength : ℕ) (owner : κ → D)
    {a : ℝ} (ha : 0 < a) (size : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (hρ : ∀ c u, 0 ≤ ρ c u)
    (outer γ : D → ℝ) (word : D → Fin (B ^ wordLength))
    (opened : ∀ c, Finset (A c)) (c : κ) (r : A c) (hr : r ∉ opened c)
    (τ₀ : CellPermutations A) (width countCap pivotBound tailBound : ℝ)
    (hγ : γ (owner c) ≠ 0)
    (hgap : pivotBound + tailBound <
      1 / |γ (owner c)| - (1 / (B : ℝ) ^ wordLength) / |γ (owner c)|)
    (hvalues : ∀ u ∈ availableLabels (opened c) (τ₀ c),
      a ^ size ⟨c, r⟩ * ρ c u ≤ pivotBound)
    (htail : ∀ σ, SameOpened A opened σ τ₀ →
      realTowerHiddenValue A owner a size ρ opened ⟨c, r⟩ σ ≤ tailBound)
    (hwidth : ((1 / (B : ℝ) ^ wordLength) / |γ (owner c)| + tailBound) /
      a ^ size ⟨c, r⟩ ≤ width)
    (hcount : ∀ u v : ℝ, v - u ≤ width →
      (((univ : Finset (A c)).filter (fun x => u ≤ ρ c x ∧ ρ c x ≤ v)).card : ℝ) ≤ countCap) :
    ((targetPotentialPlaces A opened c r
      (realRowWordTarget A hB wordLength owner a size ρ outer γ word) τ₀).card : ℝ) ≤
        countCap := by
  let current : TowerCard A := ⟨c, r⟩
  let target := realRowWordTarget A hB wordLength owner a size ρ outer γ word
  let P : CellPermutations A → Prop := fun σ => SameOpened A opened σ τ₀ ∧ target σ
  have hscale : 0 < a ^ size current := Real.rpow_pos_of_pos ha _
  have hpre (σ : CellPermutations A) (hσ : SameOpened A opened σ τ₀) :
      σ c ∈ prefixPerms (opened c) (τ₀ c) :=
    (mem_prefixPerms _ _ _).mpr (fun u hu => hσ c u hu)
  obtain ⟨u, hu⟩ := scaled_word_tower_pivot_in_one_interval hB wordLength
    (word (owner c)) hγ P (fun σ => realTowerCardTerm A a size ρ σ current)
    (realTowerHiddenValue A owner a size ρ opened current)
    (realTowerOpenedValue A owner a size ρ outer opened τ₀ (owner c)) pivotBound tailBound hgap
    (by
      intro σ hσ
      exact ⟨realTowerCardTerm_nonneg A ha size ρ hρ σ current,
        hvalues _ (rank_mem_available hr (hpre σ hσ.1))⟩)
    (by
      intro σ hσ
      exact ⟨realTowerHiddenValue_nonneg A owner ha size ρ hρ opened current σ,
        htail σ hσ.1⟩)
    (by
      intro σ hσ
      rw [← realTowerRowValue_eq_open_pivot_hidden A owner a size ρ outer γ opened current hr hσ.1]
      exact hσ.2 (owner c))
  let v : ℝ := u + ((1 / (B : ℝ) ^ wordLength) / |γ (owner c)| + tailBound)
  let places := targetPotentialPlaces A opened c r target τ₀
  let intervalPlaces := (univ : Finset (A c)).filter (fun x =>
    u / a ^ size current ≤ ρ c x ∧ ρ c x ≤ v / a ^ size current)
  have hsub : places ⊆ intervalPlaces := by
    intro x hx
    obtain ⟨σ, hσ, ht, heq⟩ := (mem_filter.mp hx).2
    obtain ⟨hlo, hhi⟩ := hu σ ⟨hσ, ht⟩
    change u ≤ a ^ size current * ρ c (σ c r) at hlo
    change a ^ size current * ρ c (σ c r) ≤ v at hhi
    rw [heq] at hlo hhi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact (div_le_iff₀ hscale).mpr (by nlinarith)
    · exact (le_div_iff₀ hscale).mpr (by nlinarith)
  have hcard : (places.card : ℝ) ≤ intervalPlaces.card := by exact_mod_cast card_le_card hsub
  have hwidth' : v / a ^ size current - u / a ^ size current ≤ width := by
    have he : v / a ^ size current - u / a ^ size current =
        ((1 / (B : ℝ) ^ wordLength) / |γ (owner c)| + tailBound) / a ^ size current := by
      dsimp only [v]
      ring
    rw [he]
    exact hwidth
  exact hcard.trans (hcount _ _ hwidth')

/-- the finite full-card tower probability bound.
The exact full Poisson weights, real sizes and signed row values occur
in the conclusion. Only the displayed deterministic geometry and the
true coefficient count remain as finite inputs.
-/
theorem full_card_word_tower_probability_le
    {R rank B : ℕ} {pivot : Fin rank} (hB : 0 < B) (wordLength : ℕ) (owner : κ → D)
    {a : ℝ} (ha : 0 < a) (theta mean : Fin rank → ℝ) (vbar : Fin rank → ℤ)
    (hmean : ∀ b, 0 ≤ mean b) (hμ : 0 < mean pivot)
    {H L : ℝ} (hH : 16 ≤ H) (hL : 16 ≤ L) (hsquare : H ^ 2 ≤ mean pivot)
    (hbulk : (L + 4) * H ≤ mean pivot / 2)
    (α : ℝ) (base : κ → ℝ) (j : ∀ c, A c → ℤ)
    (cards : ∀ c, A c → MultiCard pivot) (ρ : ∀ c, A c → ℝ)
    (hρ : ∀ c u, 0 ≤ ρ c u) (outer γ : D → ℝ) (word : D → Fin (B ^ wordLength))
    (cell : Fin R → κ) (selected : ∀ i, A (cell i))
    (opened : Fin R → ∀ c, Finset (A c))
    (hselected : ∀ i, selected i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → selected j ∈ opened i (cell j))
    (hcell : ∀ c u, InMultiCell (pivot := pivot) theta mean vbar α (base c) H (j c u))
    (htypical : ∀ i r, r ∉ opened i (cell i) → IsTypicalCard theta mean L H (cards (cell i) r))
    (hcards : ∀ i r, r ∉ opened i (cell i) →
      base (cell i) - 2 * H ≤ cardSize theta vbar (cards (cell i) r) ∧
        cardSize theta vbar (cards (cell i) r) < base (cell i) + H)
    (width countCap : κ → ℝ) (pivotBound tailBound : Fin R → ℝ)
    (hγ : ∀ i, γ (owner (cell i)) ≠ 0)
    (hgap : ∀ i, pivotBound i + tailBound i <
      1 / |γ (owner (cell i))| - (1 / (B : ℝ) ^ wordLength) / |γ (owner (cell i))|)
    (hvalues : ∀ i u, a ^ cardSize theta vbar (cards (cell i) (selected i)) *
      ρ (cell i) u ≤ pivotBound i)
    (htail : ∀ i σ, realTowerHiddenValue A owner a
      (fun v => cardSize theta vbar (cards v.1 v.2)) ρ (opened i) ⟨cell i, selected i⟩ σ ≤ tailBound i)
    (hwidth : ∀ i,
      ((1 / (B : ℝ) ^ wordLength) / |γ (owner (cell i))| + tailBound i) /
        a ^ cardSize theta vbar (cards (cell i) (selected i)) ≤ width (cell i))
    (hcount : ∀ c u v, v - u ≤ width c →
      (((univ : Finset (A c)).filter (fun x => u ≤ ρ c x ∧ ρ c x ≤ v)).card : ℝ) ≤ countCap c)
    (probabilityBound : ℝ) (hprobabilityBound : 0 ≤ probabilityBound)
    (hbudget : ∀ i, Real.exp (5 * L) * countCap (cell i) /
      ((Fintype.card (A (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ probabilityBound)
    (htotal : 0 < ∑ σ : CellPermutations A,
      cellAssignmentProduct A (fun c u r =>
        fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r)) σ) :
    (∑ σ ∈ univ.filter (realRowWordTarget A hB wordLength owner a
        (fun v => cardSize theta vbar (cards v.1 v.2)) ρ outer γ word),
      cellAssignmentProduct A (fun c u r =>
        fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r)) σ) /
      (∑ σ : CellPermutations A,
        cellAssignmentProduct A (fun c u r =>
          fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r)) σ) ≤
        probabilityBound ^ R := by
  apply target_probability_le_of_potential_places A cell selected opened hselected hmono hexposed
    (fun c u r => fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r))
    (fun c u r => fullCardWeight_nonneg hmean _ _) htotal
    (Real.exp (5 * L)) probabilityBound (Real.one_le_exp (by linarith)) hprobabilityBound
  · intro i σ
    exact fixedCardComparison_full_of_multi_cell vbar hmean hμ hH hL hsquare hbulk
      (j (cell i)) (cards (cell i)) (opened i (cell i)) σ (selected i) (hselected i)
      (fun u _ => hcell (cell i) u) (htypical i) (hcards i)
  · intro i σ
    have hc := real_targetPotentialPlaces_card_le_word A hB wordLength owner ha
      (fun v => cardSize theta vbar (cards v.1 v.2)) ρ hρ outer γ word
      (opened i) (cell i) (selected i) (hselected i) σ
      (width (cell i)) (countCap (cell i)) (pivotBound i) (tailBound i)
      (hγ i) (hgap i) (fun u _ => hvalues i u) (fun σ _ => htail i σ)
      (hwidth i) (hcount (cell i))
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos (5 * L)).le)
      (Nat.cast_nonneg (availableLabels (opened i (cell i)) (σ (cell i))).card)
    rw [card_availableLabels] at hbound
    simpa only [card_availableLabels] using hbound.trans (hbudget i)

#print axioms real_targetPotentialPlaces_card_le_word
#print axioms full_card_word_tower_probability_le

end LambertDigits.MultiValue.Model.Exponential
