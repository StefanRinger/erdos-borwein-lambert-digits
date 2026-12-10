import LambertDigits.Pisot.Transfer.ExchangeTorus

/-! # The global causal exchange chain for torus itineraries

The compatible slots and their actual revealed prefixes come from.
The causal chain already proved there is applied directly to the new
torus target sets. The external vector stays fixed under every permutation.
-/

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Pisot.Transfer

variable {κ D : Type} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (Cards : κ → Type) [∀ c, Fintype (Cards c)] [∀ c, DecidableEq (Cards c)]

def rowCubeTarget {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (v : Fin q → ℝ) (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ) (ell : ℕ)
    (owner : κ → D) (a : ℝ) (height : TowerCard Cards → ℤ)
    (ρ : ∀ c, Cards c → ℝ) (outer γ : D → ℝ)
    (outerVector : D → Fin q → ℝ) (word : D → Fin ell → Fin q → Fin J)
    (σ : CellPermutations Cards) : Prop :=
  ∀ d, cubeItinerary A J hJ θ (torusQuotient
    (outerVector d + towerRowValue Cards owner a height ρ outer γ σ d • v)) ell 0 = word d

/-- The genuine compatible places of the global prefix lie in one short
coefficient interval, even with arbitrary fixed contracting row shifts. -/
theorem targetPotentialPlaces_card_le_cube {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
    (G : CubeExchangeGeometry A β v J hJ) (ell : ℕ) (hell : 1 ≤ ell) (θ : Fin q → ℝ)
    (owner : κ → D) {a : ℝ} (ha : 0 < a) (height : TowerCard Cards → ℤ)
    (ρ : ∀ c, Cards c → ℝ) (hρ : ∀ c u, 0 ≤ ρ c u)
    (outer γ : D → ℝ) (outerVector : D → Fin q → ℝ)
    (word : D → Fin ell → Fin q → Fin J)
    (opened : ∀ c, Finset (Cards c)) (c : κ) (r : Cards c) (hr : r ∉ opened c)
    (τ₀ : CellPermutations Cards)
    (α : ℝ) (e : ℤ → ℤ) (j₀ : ℤ) {Δ : ℕ}
    (index : Cards c → Fin Δ) (hinj : Function.Injective index)
    (hρeq : ∀ u, ρ c u = placePower a α e j₀ index u)
    (δ ρmin H τ : ℝ) (hγ : γ (owner c) ≠ 0)
    (hgap : H + τ < G.gap / |γ (owner c)|)
    (hvalues : ∀ u ∈ availableLabels (opened c) (τ₀ c),
      a ^ (height ⟨c, r⟩) * ρ c u ≤ H)
    (htail : ∀ σ, SameOpened Cards opened σ τ₀ →
      towerHiddenValue Cards owner a height ρ opened ⟨c, r⟩ σ ≤ τ)
    (hwidth : ((G.width / β ^ ell) / |γ (owner c)| + τ) / a ^ (height ⟨c, r⟩) ≤
      ρmin * Real.log a * δ)
    (hcount : ∀ u t : ℝ, t - u ≤ ρmin * Real.log a * δ →
      powerMantissaCount a α e j₀ Δ u t ≤ 4 * (Δ : ℝ) * δ) :
    ((targetPotentialPlaces Cards opened c r
      (rowCubeTarget Cards A v J hJ θ ell owner a height ρ outer γ outerVector word) τ₀).card : ℝ) ≤
        4 * (Δ : ℝ) * δ := by
  let current : TowerCard Cards := ⟨c, r⟩
  let target := rowCubeTarget Cards A v J hJ θ ell owner a height ρ outer γ outerVector word
  let P : CellPermutations Cards → Prop := fun σ => SameOpened Cards opened σ τ₀ ∧ target σ
  have hscale : 0 < a ^ (height current) := zpow_pos ha _
  have hpre (σ : CellPermutations Cards) (hσ : SameOpened Cards opened σ τ₀) :
      σ c ∈ prefixPerms (opened c) (τ₀ c) :=
    (mem_prefixPerms _ _ _).mpr (fun u hu => hσ c u hu)
  obtain ⟨u, hu⟩ := G.isolate ell hell θ (outerVector (owner c)) (word (owner c))
    (CellPermutations Cards) P (fun σ => towerCardTerm Cards a height ρ σ current)
    (towerHiddenValue Cards owner a height ρ opened current) (γ (owner c))
    (towerOpenedValue Cards owner a height ρ outer opened τ₀ (owner c)) H τ hγ hgap
    (by
      intro σ hσ
      exact ⟨towerCardTerm_nonneg Cards ha height ρ hρ σ current,
        hvalues _ (rank_mem_available hr (hpre σ hσ.1))⟩)
    (by
      intro σ hσ
      exact ⟨towerHiddenValue_nonneg Cards owner ha height ρ hρ opened current σ,
        htail σ hσ.1⟩)
    (by
      intro σ hσ
      rw [← towerRowValue_eq_open_pivot_hidden Cards owner a height ρ outer γ opened current hr hσ.1]
      exact hσ.2 (owner c))
  let t : ℝ := u + ((G.width / β ^ ell) / |γ (owner c)| + τ)
  let places := targetPotentialPlaces Cards opened c r target τ₀
  let intervalPlaces := (univ : Finset (Cards c)).filter (fun x =>
    u / a ^ (height current) ≤ placePower a α e j₀ index x ∧
      placePower a α e j₀ index x ≤ t / a ^ (height current))
  have hsub : places ⊆ intervalPlaces := by
    intro x hx
    obtain ⟨σ, hσ, ht, heq⟩ := (mem_filter.mp hx).2
    obtain ⟨hlo, hhi⟩ := hu σ ⟨hσ, ht⟩
    change u ≤ a ^ (height current) * ρ c (σ c r) at hlo
    change a ^ (height current) * ρ c (σ c r) ≤ t at hhi
    rw [heq, hρeq] at hlo hhi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact (div_le_iff₀ hscale).mpr (by nlinarith)
    · exact (le_div_iff₀ hscale).mpr (by nlinarith)
  have hcard : (places.card : ℝ) ≤ intervalPlaces.card := by exact_mod_cast card_le_card hsub
  have hwidth' : t / a ^ (height current) - u / a ^ (height current) ≤
      ρmin * Real.log a * δ := by
    have heq : t / a ^ (height current) - u / a ^ (height current) =
        ((G.width / β ^ ell) / |γ (owner c)| + τ) / a ^ (height current) := by
      dsimp only [t]
      ring
    rw [heq]
    exact hwidth
  exact hcard.trans ((card_placePower_interval_le a α e j₀ index hinj _ _).trans
    (hcount _ _ hwidth'))

/-- The actual Poisson assignment product contracts by one factor at each
selected card. Existing proves causal adaptedness and the weighted chain.
-/
theorem paper_cube_tower_probability_le {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
    (G : CubeExchangeGeometry A β v J hJ) {R : ℕ}
    (ell : ℕ) (hell : 1 ≤ ell) (θpart : Fin q → ℝ) (owner : κ → D)
    {a α ktype c₀ μ : ℝ} (ha : 1 < a) (hk : 2 ≤ ktype) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-ktype) ≤ |α - (p : ℝ) / q|)
    (hμ : 36 ≤ μ) (vbar : ℤ) (b : κ → ℝ)
    (height : TowerCard Cards → ℤ) (ρ : ∀ c, Cards c → ℝ)
    (outer γ : D → ℝ) (outerVector : D → Fin q → ℝ)
    (word : D → Fin ell → Fin q → Fin J)
    (cell : Fin R → κ) (rank : ∀ i, Cards (cell i))
    (opened : Fin R → ∀ c, Finset (Cards c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (j₀ : κ → ℤ) (Δ : κ → ℕ) (e : κ → ℤ → ℤ)
    (index : ∀ c, Cards c → Fin (Δ c)) (hinj : ∀ c, Function.Injective (index c))
    (hρeq : ∀ c u, ρ c u = placePower a α (e c) (j₀ c) (index c) u)
    (hΔ : ∀ c, mantissaThreshold ha hk hc₀ htype ≤ Δ c)
    (ρmin : κ → ℝ) (hρmin : ∀ c, 0 < ρmin c)
    (hρall : ∀ c h, h ∈ range (Δ c) →
      ρmin c ≤ powerMantissaValue a α (e c) (j₀ c + (h : ℤ)))
    (hcell : ∀ c u, InPaperCell α μ (b c) (poissonCellHeight μ) vbar
      (j₀ c + ((index c u : ℕ) : ℤ)))
    (hcards : ∀ i r, r ∉ opened i (cell i) →
      b (cell i) - 2 * (poissonCellHeight μ : ℝ) ≤ (height ⟨cell i, r⟩ : ℝ) ∧
        (height ⟨cell i, r⟩ : ℝ) ≤ b (cell i) + (poissonCellHeight μ : ℝ))
    (H τ : Fin R → ℝ) (hγ : ∀ i, γ (owner (cell i)) ≠ 0)
    (hgap : ∀ i, H i + τ i < G.gap / |γ (owner (cell i))|)
    (hvalues : ∀ i u, a ^ (height ⟨cell i, rank i⟩) * ρ (cell i) u ≤ H i)
    (htail : ∀ i σ, towerHiddenValue Cards owner a height ρ (opened i) ⟨cell i, rank i⟩ σ ≤ τ i)
    (hwidth : ∀ i,
      ((G.width / β ^ ell) / |γ (owner (cell i))| + τ i) / a ^ (height ⟨cell i, rank i⟩) ≤
        ρmin (cell i) * Real.log a * cellWidth ktype (Δ (cell i)))
    (θ : ℝ) (hθ : 0 ≤ θ)
    (hbudget : ∀ i, Real.exp 7 * (4 * (Δ (cell i) : ℝ) * cellWidth ktype (Δ (cell i))) /
      ((Fintype.card (Cards (cell i)) - (opened i (cell i)).card : ℕ) : ℝ) ≤ θ)
    (htotal : 0 < ∑ σ : CellPermutations Cards,
      cellAssignmentProduct Cards (fun c => paperCardWeight μ α vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) :
    (∑ σ ∈ univ.filter (rowCubeTarget Cards A v J hJ θpart ell owner a height ρ outer γ outerVector word),
      cellAssignmentProduct Cards (fun c => paperCardWeight μ α vbar
        (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) /
      (∑ σ : CellPermutations Cards,
        cellAssignmentProduct Cards (fun c => paperCardWeight μ α vbar
          (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩)) σ) ≤ θ ^ R := by
  have ha₀ : 0 < a := by linarith
  have hρ : ∀ c u, 0 ≤ ρ c u := by
    intro c u
    rw [hρeq c u]
    exact (Real.rpow_pos_of_pos ha₀ _).le
  apply target_probability_le_of_potential_places Cards cell rank opened hrank hmono hexposed
    (fun c => paperCardWeight μ α vbar
      (fun u => j₀ c + ((index c u : ℕ) : ℤ)) (fun r => height ⟨c, r⟩))
    (fun c u r => integerPoissonWeight_nonneg (by linarith) _) htotal
    (Real.exp 7) θ (Real.one_le_exp (by norm_num)) hθ
  · intro i σ
    exact fixedCardComparison_of_paper_cell hμ vbar _ _
      (opened i (cell i)) σ (rank i) (hrank i)
      (fun u _ => hcell (cell i) u) (fun r hr => hcards i r hr)
  · intro i σ
    have hc := targetPotentialPlaces_card_le_cube Cards G ell hell θpart owner ha₀ height ρ hρ
      outer γ outerVector word (opened i) (cell i) (rank i) (hrank i) σ α
      (e (cell i)) (j₀ (cell i)) (index (cell i)) (hinj (cell i)) (hρeq (cell i))
      (cellWidth ktype (Δ (cell i))) (ρmin (cell i)) (H i) (τ i)
      (hγ i) (hgap i) (fun u _ => hvalues i u) (fun σ _ => htail i σ)
      (hwidth i)
      (powerMantissaCount_le_of_threshold ha hk hc₀ htype (hΔ (cell i))
        (j₀ (cell i)) (e (cell i)) (ρmin (cell i)) (hρmin (cell i)) (hρall (cell i)))
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (Real.exp_pos 7).le)
      (Nat.cast_nonneg (availableLabels (opened i (cell i)) (σ (cell i))).card)
    rw [card_availableLabels] at hbound
    simpa only [card_availableLabels] using hbound.trans (hbudget i)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.targetPotentialPlaces_card_le_cube
#print axioms LambertDigits.Pisot.Transfer.paper_cube_tower_probability_le
