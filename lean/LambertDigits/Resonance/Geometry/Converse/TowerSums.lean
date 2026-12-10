import LambertDigits.Resonance.Geometry.Converse.TowerChain

/-!
# Open, current and hidden contributions of the actual row sum

Cells are assigned to their dilation. The same finite set of actual
cards is partitioned into the opened prefix, the current pivot and the
hidden remainder. The opened sum is proved prefix measurable.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (A : κ → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

abbrev TowerCard := Σ c, A c

def towerRowCards (owner : κ → D) (d : D) : Finset (TowerCard A) :=
  univ.filter (fun v => owner v.1 = d)

def towerOpenedCards (opened : ∀ c, Finset (A c)) : Finset (TowerCard A) :=
  univ.filter (fun v => v.2 ∈ opened v.1)

def towerCardTerm (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (σ : CellPermutations A) (v : TowerCard A) : ℝ :=
  a ^ (height v) * ρ v.1 (σ v.1 v.2)

def towerRowValue (owner : κ → D) (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (outer γ : D → ℝ) (σ : CellPermutations A) (d : D) : ℝ :=
  γ d * (outer d + ∑ v ∈ towerRowCards A owner d, towerCardTerm A a height ρ σ v)

def towerOpenedValue (owner : κ → D) (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (outer : D → ℝ) (opened : ∀ c, Finset (A c))
    (σ : CellPermutations A) (d : D) : ℝ :=
  outer d + ∑ v ∈ towerRowCards A owner d ∩ towerOpenedCards A opened,
    towerCardTerm A a height ρ σ v

def towerHiddenCards (owner : κ → D) (opened : ∀ c, Finset (A c))
    (current : TowerCard A) : Finset (TowerCard A) :=
  (towerRowCards A owner (owner current.1) \ towerOpenedCards A opened).erase current

def towerHiddenValue (owner : κ → D) (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (opened : ∀ c, Finset (A c))
    (current : TowerCard A) (σ : CellPermutations A) : ℝ :=
  ∑ v ∈ towerHiddenCards A owner opened current, towerCardTerm A a height ρ σ v

theorem towerCardTerm_eq_of_opened
    (a : ℝ) (height : TowerCard A → ℤ) (ρ : ∀ c, A c → ℝ)
    (opened : ∀ c, Finset (A c)) {σ τ : CellPermutations A}
    (h : SameOpened A opened σ τ) {v : TowerCard A}
    (hv : v ∈ towerOpenedCards A opened) :
    towerCardTerm A a height ρ σ v = towerCardTerm A a height ρ τ v := by
  unfold towerCardTerm
  rw [h v.1 v.2 (mem_filter.mp hv).2]

theorem towerOpenedValue_eq_of_sameOpened
    (owner : κ → D) (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (outer : D → ℝ) (opened : ∀ c, Finset (A c))
    {σ τ : CellPermutations A} (h : SameOpened A opened σ τ) (d : D) :
    towerOpenedValue A owner a height ρ outer opened σ d =
      towerOpenedValue A owner a height ρ outer opened τ d := by
  unfold towerOpenedValue
  congr 1
  apply sum_congr rfl
  intro v hv
  exact towerCardTerm_eq_of_opened A a height ρ opened h (mem_inter.mp hv).2

/-- Exact decomposition of the original row value; no independently
chosen base or remainder value is used. -/
theorem towerRowValue_eq_open_pivot_hidden
    (owner : κ → D) (a : ℝ) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (outer γ : D → ℝ) (opened : ∀ c, Finset (A c))
    (current : TowerCard A) (hcurrent : current.2 ∉ opened current.1)
    {σ τ : CellPermutations A} (h : SameOpened A opened σ τ) :
    towerRowValue A owner a height ρ outer γ σ (owner current.1) =
      γ (owner current.1) *
        (towerOpenedValue A owner a height ρ outer opened τ (owner current.1) +
          towerCardTerm A a height ρ σ current +
            towerHiddenValue A owner a height ρ opened current σ) := by
  have hc : current ∈ towerRowCards A owner (owner current.1) \ towerOpenedCards A opened := by
    simpa only [mem_sdiff, towerRowCards, towerOpenedCards, mem_filter, mem_univ,
      true_and, and_true, eq_self_iff_true, true_and] using hcurrent
  have hsplit := sum_inter_add_sum_sdiff
    (towerRowCards A owner (owner current.1)) (towerOpenedCards A opened)
    (towerCardTerm A a height ρ σ)
  have hpivot := sum_erase_add
    (towerRowCards A owner (owner current.1) \ towerOpenedCards A opened)
    (towerCardTerm A a height ρ σ) hc
  have hbase := towerOpenedValue_eq_of_sameOpened A owner a height ρ outer opened h
    (owner current.1)
  unfold towerOpenedValue at hbase
  unfold towerRowValue towerHiddenValue towerHiddenCards towerOpenedValue
  rw [← hsplit]
  rw [← hpivot]
  rw [← hbase]
  ring

theorem towerCardTerm_nonneg {a : ℝ} (ha : 0 < a)
    (height : TowerCard A → ℤ) (ρ : ∀ c, A c → ℝ)
    (hρ : ∀ c u, 0 ≤ ρ c u) (σ : CellPermutations A) (v : TowerCard A) :
    0 ≤ towerCardTerm A a height ρ σ v :=
  mul_nonneg (zpow_pos ha _).le (hρ _ _)

theorem towerHiddenValue_nonneg
    (owner : κ → D) {a : ℝ} (ha : 0 < a) (height : TowerCard A → ℤ)
    (ρ : ∀ c, A c → ℝ) (hρ : ∀ c u, 0 ≤ ρ c u)
    (opened : ∀ c, Finset (A c)) (current : TowerCard A) (σ : CellPermutations A) :
    0 ≤ towerHiddenValue A owner a height ρ opened current σ :=
  sum_nonneg (fun v _ => towerCardTerm_nonneg A ha height ρ hρ σ v)

#print axioms towerOpenedValue_eq_of_sameOpened
#print axioms towerRowValue_eq_open_pivot_hidden
#print axioms towerHiddenValue_nonneg

end LambertDigits.Resonance.Geometry.Converse
