import LambertDigits.MultiValue.Model.Exponential.RealTower
import LambertDigits.MultiValue.Model.Exponential.CardGeometry
import LambertDigits.Pisot.Transfer.ExchangeTorus

/-! # Finite torus cube atoms for full-card towers

the actual cube-itinerary target, exact opened contribution and actual
hidden tail are assembled on the same prefix class. Cards coefficient count
on the complete site interval is used only after the target has confined
the pivot to one short interval. The full Poisson exchange constant is
proved here, including zero means in nonpivot classes.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Pisot

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.MultiValue.Model.Exponential
open scoped Classical

variable {κ D : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (Cards : κ → Type) [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]

def realRowCubeTarget {q : ℕ} (Φ : Matrix (Fin q) (Fin q) ℤ)
    (v : Fin q → ℝ) (grid : ℕ) (hgrid : 0 < grid) (partition : Fin q → ℝ) (wordLength : ℕ)
    (owner : κ → D) (a : ℝ) (size : TowerCard Cards → ℝ)
    (ρ : ∀ c, Cards c → ℝ) (outer γ : D → ℝ)
    (outerVector : D → Fin q → ℝ) (word : D → Fin wordLength → Fin q → Fin grid)
    (σ : CellPermutations Cards) : Prop :=
  ∀ d, cubeItinerary Φ grid hgrid partition (torusQuotient
    (outerVector d + realTowerRowValue Cards owner a size ρ outer γ σ d • v)) wordLength 0 = word d

/-- The actual target-compatible placements lie in one coefficient
interval. The counting hypothesis concerns all sites, before restriction
to the still free sites or to an outside-count vector. -/
theorem real_targetPotentialPlaces_card_le_cube
    {q : ℕ} {Φ : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
    {grid : ℕ} {hgrid : 0 < grid} (G : CubeExchangeGeometry Φ β v grid hgrid)
    (wordLength : ℕ) (hwordLength : 1 ≤ wordLength) (partition : Fin q → ℝ) (owner : κ → D)
    {a : ℝ} (ha : 0 < a) (size : TowerCard Cards → ℝ)
    (ρ : ∀ c, Cards c → ℝ) (hρ : ∀ c u, 0 ≤ ρ c u)
    (outer γ : D → ℝ) (outerVector : D → Fin q → ℝ) (word : D → Fin wordLength → Fin q → Fin grid)
    (opened : ∀ c, Finset (Cards c)) (c : κ) (r : Cards c) (hr : r ∉ opened c)
    (τ₀ : CellPermutations Cards) (width countCap pivotBound tailBound : ℝ)
    (hγ : γ (owner c) ≠ 0)
    (hgap : pivotBound + tailBound <
      G.gap / |γ (owner c)|)
    (hvalues : ∀ u ∈ availableLabels (opened c) (τ₀ c),
      a ^ size ⟨c, r⟩ * ρ c u ≤ pivotBound)
    (htail : ∀ σ, SameOpened Cards opened σ τ₀ →
      realTowerHiddenValue Cards owner a size ρ opened ⟨c, r⟩ σ ≤ tailBound)
    (hwidth : ((G.width / β ^ wordLength) / |γ (owner c)| + tailBound) /
      a ^ size ⟨c, r⟩ ≤ width)
    (hcount : ∀ u v : ℝ, v - u ≤ width →
      (((univ : Finset (Cards c)).filter (fun x => u ≤ ρ c x ∧ ρ c x ≤ v)).card : ℝ) ≤ countCap) :
    ((targetPotentialPlaces Cards opened c r
      (realRowCubeTarget Cards Φ v grid hgrid partition wordLength owner a size ρ outer γ outerVector word) τ₀).card : ℝ) ≤
        countCap := by
  let current : TowerCard Cards := ⟨c, r⟩
  let target := realRowCubeTarget Cards Φ v grid hgrid partition wordLength owner a size ρ outer γ outerVector word
  let P : CellPermutations Cards → Prop := fun σ => SameOpened Cards opened σ τ₀ ∧ target σ
  have hscale : 0 < a ^ size current := Real.rpow_pos_of_pos ha _
  have hpre (σ : CellPermutations Cards) (hσ : SameOpened Cards opened σ τ₀) :
      σ c ∈ prefixPerms (opened c) (τ₀ c) :=
    (mem_prefixPerms _ _ _).mpr (fun u hu => hσ c u hu)
  obtain ⟨u, hu⟩ := G.isolate wordLength hwordLength partition (outerVector (owner c))
    (word (owner c)) (CellPermutations Cards) P (fun σ => realTowerCardTerm Cards a size ρ σ current)
    (realTowerHiddenValue Cards owner a size ρ opened current) (γ (owner c))
    (realTowerOpenedValue Cards owner a size ρ outer opened τ₀ (owner c)) pivotBound tailBound hγ hgap
    (by
      intro σ hσ
      exact ⟨realTowerCardTerm_nonneg Cards ha size ρ hρ σ current,
        hvalues _ (rank_mem_available hr (hpre σ hσ.1))⟩)
    (by
      intro σ hσ
      exact ⟨realTowerHiddenValue_nonneg Cards owner ha size ρ hρ opened current σ,
        htail σ hσ.1⟩)
    (by
      intro σ hσ
      rw [← realTowerRowValue_eq_open_pivot_hidden Cards owner a size ρ outer γ opened current hr hσ.1]
      exact hσ.2 (owner c))
  let v : ℝ := u + ((G.width / β ^ wordLength) / |γ (owner c)| + tailBound)
  let places := targetPotentialPlaces Cards opened c r target τ₀
  let intervalPlaces := (univ : Finset (Cards c)).filter (fun x =>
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
        ((G.width / β ^ wordLength) / |γ (owner c)| + tailBound) / a ^ size current := by
      dsimp only [v]
      ring
    rw [he]
    exact hwidth
  exact hcard.trans (hcount _ _ hwidth')

/-- the finite full-card torus tower probability bound.
The exact full Poisson weights, real sizes, fixed exterior vectors and signed row values occur
in the conclusion. Only the displayed deterministic geometry and the
true coefficient count remain as finite inputs.
-/
theorem full_card_cube_tower_probability_le
    {R rank q : ℕ} {pivot : Fin rank}
    {Φ : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
    {grid : ℕ} {hgrid : 0 < grid} (G : CubeExchangeGeometry Φ β v grid hgrid)
    (wordLength : ℕ) (hwordLength : 1 ≤ wordLength) (partition : Fin q → ℝ) (owner : κ → D)
    {a : ℝ} (ha : 0 < a) (theta mean : Fin rank → ℝ) (vbar : Fin rank → ℤ)
    (hmean : ∀ b, 0 ≤ mean b) (hμ : 0 < mean pivot)
    {H L : ℝ} (hH : 16 ≤ H) (hL : 16 ≤ L) (hsquare : H ^ 2 ≤ mean pivot)
    (hbulk : (L + 4) * H ≤ mean pivot / 2)
    (α : ℝ) (base : κ → ℝ) (j : ∀ c, Cards c → ℤ)
    (cards : ∀ c, Cards c → MultiCard pivot) (ρ : ∀ c, Cards c → ℝ)
    (hρ : ∀ c u, 0 ≤ ρ c u) (outer γ : D → ℝ) (outerVector : D → Fin q → ℝ) (word : D → Fin wordLength → Fin q → Fin grid)
    (cell : Fin R → κ) (selected : ∀ i, Cards (cell i))
    (opened : Fin R → ∀ c, Finset (Cards c))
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
      G.gap / |γ (owner (cell i))|)
    (hvalues : ∀ i u, a ^ cardSize theta vbar (cards (cell i) (selected i)) *
      ρ (cell i) u ≤ pivotBound i)
    (htail : ∀ i σ, realTowerHiddenValue Cards owner a
      (fun v => cardSize theta vbar (cards v.1 v.2)) ρ (opened i) ⟨cell i, selected i⟩ σ ≤ tailBound i)
    (hwidth : ∀ i,
      ((G.width / β ^ wordLength) / |γ (owner (cell i))| + tailBound i) /
        a ^ cardSize theta vbar (cards (cell i) (selected i)) ≤ width (cell i))
    (hcount : ∀ c u v, v - u ≤ width c →
      (((univ : Finset (Cards c)).filter (fun x => u ≤ ρ c x ∧ ρ c x ≤ v)).card : ℝ) ≤ countCap c)
    (probabilityBound : ℝ) (hprobabilityBound : 0 ≤ probabilityBound)
    (hbudget : ∀ i, Real.exp (5 * L) * countCap (cell i) /
      ((Fintype.card (Cards (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ probabilityBound)
    (htotal : 0 < ∑ σ : CellPermutations Cards,
      cellAssignmentProduct Cards (fun c u r =>
        fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r)) σ) :
    (∑ σ ∈ univ.filter (realRowCubeTarget Cards Φ v grid hgrid partition wordLength owner a
        (fun v => cardSize theta vbar (cards v.1 v.2)) ρ outer γ outerVector word),
      cellAssignmentProduct Cards (fun c u r =>
        fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r)) σ) /
      (∑ σ : CellPermutations Cards,
        cellAssignmentProduct Cards (fun c u r =>
          fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r)) σ) ≤
        probabilityBound ^ R := by
  apply target_probability_le_of_potential_places Cards cell selected opened hselected hmono hexposed
    (fun c u r => fullCardWeight mean (siteOffset α (vbar pivot) (j c u)) (cards c r))
    (fun c u r => fullCardWeight_nonneg hmean _ _) htotal
    (Real.exp (5 * L)) probabilityBound (Real.one_le_exp (by linarith)) hprobabilityBound
  · intro i σ
    exact fixedCardComparison_full_of_multi_cell vbar hmean hμ hH hL hsquare hbulk
      (j (cell i)) (cards (cell i)) (opened i (cell i)) σ (selected i) (hselected i)
      (fun u _ => hcell (cell i) u) (htypical i) (hcards i)
  · intro i σ
    have hc := real_targetPotentialPlaces_card_le_cube Cards G wordLength hwordLength partition owner ha
      (fun v => cardSize theta vbar (cards v.1 v.2)) ρ hρ outer γ outerVector word
      (opened i) (cell i) (selected i) (hselected i) σ
      (width (cell i)) (countCap (cell i)) (pivotBound i) (tailBound i)
      (hγ i) (hgap i) (fun u _ => hvalues i u) (fun σ _ => htail i σ)
      (hwidth i) (hcount (cell i))
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos (5 * L)).le)
      (Nat.cast_nonneg (availableLabels (opened i (cell i)) (σ (cell i))).card)
    rw [card_availableLabels] at hbound
    simpa only [card_availableLabels] using hbound.trans (hbudget i)

#print axioms real_targetPotentialPlaces_card_le_cube
#print axioms full_card_cube_tower_probability_le

end LambertDigits.MultiValue.Model.Pisot
