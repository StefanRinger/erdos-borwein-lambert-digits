import LambertDigits.Resonance.Geometry.Converse.ChartsChain
import LambertDigits.Resonance.Geometry.IndependentFoundation.PoissonCells.PoissonCellProduct

/-!
# An adapted tower chain on the actual product of cell permutations

The auxiliary event at a step is the set of placements compatible with
the target and the entire opened prefix. It is therefore determined as
soon as the current card is exposed. Earlier events are proved constant
on later prefix classes, rather than postulated to be measurable.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (α : κ → Type*) [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]

abbrev CellPermutations := ∀ c, Equiv.Perm (α c)

def SameOpened (s : ∀ c, Finset (α c)) (σ τ : CellPermutations α) : Prop :=
  ∀ c r, r ∈ s c → σ c r = τ c r

theorem SameOpened.refl (s : ∀ c, Finset (α c)) (σ : CellPermutations α) :
    SameOpened α s σ σ := fun _ _ _ => rfl

theorem SameOpened.symm {s : ∀ c, Finset (α c)} {σ τ : CellPermutations α}
    (h : SameOpened α s σ τ) : SameOpened α s τ σ :=
  fun c r hr => (h c r hr).symm

theorem SameOpened.trans {s : ∀ c, Finset (α c)} {σ τ υ : CellPermutations α}
    (h : SameOpened α s σ τ) (h' : SameOpened α s τ υ) : SameOpened α s σ υ :=
  fun c r hr => (h c r hr).trans (h' c r hr)

theorem SameOpened.mono {s t : ∀ c, Finset (α c)} {σ τ : CellPermutations α}
    (h : SameOpened α t σ τ) (hst : ∀ c, s c ⊆ t c) : SameOpened α s σ τ :=
  fun c r hr => h c r (hst c hr)

theorem sameOpened_of_cell_prefix
    (s : ∀ c, Finset (α c)) (c : κ) (z : OtherCellAssignments α c)
    (σ τ : Equiv.Perm (α c)) (h : σ ∈ prefixPerms (s c) τ) :
    SameOpened α s ((cellFactorEquiv α c).symm (z, σ))
      ((cellFactorEquiv α c).symm (z, τ)) := by
  intro d r hr
  by_cases hd : d = c
  · subst d
    simpa only [cellFactorEquiv_symm_self] using (mem_prefixPerms _ _ _).mp h r hr
  · rw [cellFactorEquiv_symm_other α c d hd, cellFactorEquiv_symm_other α c d hd]

def targetPotentialPlaces (s : ∀ c, Finset (α c)) (c : κ) (r : α c)
    (target : CellPermutations α → Prop) (τ : CellPermutations α) : Finset (α c) :=
  univ.filter (fun u => ∃ σ : CellPermutations α,
    SameOpened α s σ τ ∧ target σ ∧ σ c r = u)

theorem targetPotentialPlaces_eq_of_sameOpened
    (s : ∀ c, Finset (α c)) (c : κ) (r : α c)
    (target : CellPermutations α → Prop) {σ τ : CellPermutations α}
    (h : SameOpened α s σ τ) :
    targetPotentialPlaces α s c r target σ = targetPotentialPlaces α s c r target τ := by
  ext u
  simp only [targetPotentialPlaces, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨υ, hυ, ht, hu⟩
    exact ⟨υ, hυ.trans α h, ht, hu⟩
  · rintro ⟨υ, hυ, ht, hu⟩
    exact ⟨υ, hυ.trans α (h.symm α), ht, hu⟩

def targetPlacementEvent (s : ∀ c, Finset (α c)) (c : κ) (r : α c)
    (target : CellPermutations α → Prop) (σ : CellPermutations α) : Prop :=
  σ c r ∈ targetPotentialPlaces α s c r target σ

theorem target_implies_placement (s : ∀ c, Finset (α c)) (c : κ) (r : α c)
    (target : CellPermutations α → Prop) {σ : CellPermutations α} (h : target σ) :
    targetPlacementEvent α s c r target σ :=
  mem_filter.mpr ⟨mem_univ _, σ, SameOpened.refl α s σ, h, rfl⟩

theorem targetPlacementEvent_causal
    (s t : ∀ c, Finset (α c)) (c : κ) (r : α c)
    (target : CellPermutations α → Prop) (hst : ∀ d, s d ⊆ t d) (hr : r ∈ t c)
    {σ τ : CellPermutations α} (h : SameOpened α t σ τ) :
    targetPlacementEvent α s c r target σ ↔ targetPlacementEvent α s c r target τ := by
  unfold targetPlacementEvent
  rw [h c r hr, targetPotentialPlaces_eq_of_sameOpened α s c r target (h.mono α hst)]

def cellAssignmentProduct (p : ∀ c, α c → α c → ℝ) (σ : CellPermutations α) : ℝ :=
  ∏ c, assignmentWeight (p c) (σ c)

def otherAssignmentProduct (p : ∀ c, α c → α c → ℝ)
    (c : κ) (z : OtherCellAssignments α c) : ℝ :=
  ∏ d ∈ univ.erase c,
    assignmentWeight (p d) ((cellFactorEquiv α c).symm (z, Equiv.refl (α c)) d)

theorem cellAssignmentProduct_nonneg (p : ∀ c, α c → α c → ℝ)
    (hp : ∀ c u r, 0 ≤ p c u r) (σ : CellPermutations α) :
    0 ≤ cellAssignmentProduct α p σ :=
  prod_nonneg (fun c _ => assignmentWeight_nonneg (p c) (hp c) (σ c))

theorem otherAssignmentProduct_nonneg (p : ∀ c, α c → α c → ℝ)
    (hp : ∀ c u r, 0 ≤ p c u r) (c : κ) (z : OtherCellAssignments α c) :
    0 ≤ otherAssignmentProduct α p c z :=
  prod_nonneg (fun d _ => assignmentWeight_nonneg (p d) (hp d) _)

theorem cellAssignmentProduct_factor (p : ∀ c, α c → α c → ℝ)
    (c : κ) (z : OtherCellAssignments α c) (σ : Equiv.Perm (α c)) :
    cellAssignmentProduct α p ((cellFactorEquiv α c).symm (z, σ)) =
      otherAssignmentProduct α p c z * assignmentWeight (p c) σ := by
  unfold cellAssignmentProduct otherAssignmentProduct
  rw [← mul_prod_erase univ _ (mem_univ c), cellFactorEquiv_symm_self, mul_comm]
  congr 1
  apply prod_congr rfl
  intro d hd
  have hdc : d ≠ c := (mem_erase.mp hd).1
  rw [cellFactorEquiv_symm_other α c d hdc, cellFactorEquiv_symm_other α c d hdc]

/-- No adaptedness assumption: nested actual opened sets and exposure of
earlier pivots prove all causal premises of the finite weighted chain. -/
theorem target_probability_le_of_potential_places {R : ℕ}
    (cell : Fin R → κ) (rank : ∀ i, α (cell i))
    (opened : Fin R → ∀ c, Finset (α c))
    (hrank : ∀ i, rank i ∉ opened i (cell i))
    (hmono : ∀ i j, j.val < i.val → ∀ c, opened j c ⊆ opened i c)
    (hexposed : ∀ i j, j.val < i.val → rank j ∈ opened i (cell j))
    (p : ∀ c, α c → α c → ℝ) (hp : ∀ c u r, 0 ≤ p c u r)
    (htotal : 0 < ∑ σ : CellPermutations α, cellAssignmentProduct α p σ)
    (Λ θ : ℝ) (hΛ : 1 ≤ Λ) (hθ : 0 ≤ θ)
    (hpair : ∀ i τ, fixedCardComparison (opened i (cell i)) τ (rank i) (p (cell i)) Λ)
    (target : CellPermutations α → Prop)
    (hsize : ∀ i τ,
      Λ * (targetPotentialPlaces α (opened i) (cell i) (rank i) target τ).card /
        (availableLabels (opened i (cell i)) (τ (cell i))).card ≤ θ) :
    (∑ σ ∈ univ.filter target, cellAssignmentProduct α p σ) /
      (∑ σ : CellPermutations α, cellAssignmentProduct α p σ) ≤ θ ^ R := by
  apply causal_card_chain_probability_le
    (fun i => α (cell i)) (fun i => OtherCellAssignments α (cell i))
    (fun i => cellFactorEquiv α (cell i))
    (fun i => opened i (cell i)) rank hrank
    (fun i _ => p (cell i)) (fun i _ => hp (cell i))
    (fun i => otherAssignmentProduct α p (cell i))
    (fun i => otherAssignmentProduct_nonneg α p hp (cell i))
    (cellAssignmentProduct α p) (cellAssignmentProduct_nonneg α p hp)
    (fun i => cellAssignmentProduct_factor α p (cell i)) htotal
    Λ θ hΛ hθ (fun i _ => hpair i)
    (fun i z τ => targetPotentialPlaces α (opened i) (cell i) (rank i) target
      ((cellFactorEquiv α (cell i)).symm (z, τ)))
    (by
      intro i z τ
      simpa only [cellFactorEquiv_symm_self] using
        hsize i ((cellFactorEquiv α (cell i)).symm (z, τ)))
    (fun i => targetPlacementEvent α (opened i) (cell i) (rank i) target)
  · intro i j hji z τ σ hσ
    exact targetPlacementEvent_causal α (opened j) (opened i) (cell j) (rank j)
      target (hmono i j hji) (hexposed i j hji)
      (sameOpened_of_cell_prefix α (opened i) (cell i) z σ τ hσ)
  · intro i z τ σ hσ hrow
    unfold targetPlacementEvent at hrow
    rw [cellFactorEquiv_symm_self] at hrow
    rw [targetPotentialPlaces_eq_of_sameOpened α (opened i) (cell i) (rank i) target
      (sameOpened_of_cell_prefix α (opened i) (cell i) z σ τ hσ)] at hrow
    exact hrow
  · intro σ hσ i
    exact target_implies_placement α (opened i) (cell i) (rank i) target hσ

#print axioms targetPlacementEvent_causal
#print axioms cellAssignmentProduct_factor
#print axioms target_probability_le_of_potential_places

end LambertDigits.Resonance.Geometry.Converse
