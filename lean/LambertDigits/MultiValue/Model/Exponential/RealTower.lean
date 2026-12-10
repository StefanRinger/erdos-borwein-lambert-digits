import LambertDigits.Resonance.Geometry.Converse.TowerSums
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact tower sums with real card sizes

The construction gives real sizes, so the scalar magnitude is a real power.
Cells are assigned to their dilation. The same finite set of actual
cards is partitioned into the opened prefix, the current pivot and the
hidden remainder. The opened sum is proved prefix measurable.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential

variable {κ D : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable (A : κ → Type*) [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]

def realTowerCardTerm (a : ℝ) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (σ : CellPermutations A) (v : TowerCard A) : ℝ :=
  a ^ (height v) * ρ v.1 (σ v.1 v.2)

def realTowerRowValue (owner : κ → D) (a : ℝ) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (outer γ : D → ℝ) (σ : CellPermutations A) (d : D) : ℝ :=
  γ d * (outer d + ∑ v ∈ towerRowCards A owner d, realTowerCardTerm A a height ρ σ v)

def realTowerOpenedValue (owner : κ → D) (a : ℝ) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (outer : D → ℝ) (opened : ∀ c, Finset (A c))
    (σ : CellPermutations A) (d : D) : ℝ :=
  outer d + ∑ v ∈ towerRowCards A owner d ∩ towerOpenedCards A opened,
    realTowerCardTerm A a height ρ σ v

def realTowerHiddenValue (owner : κ → D) (a : ℝ) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (opened : ∀ c, Finset (A c))
    (current : TowerCard A) (σ : CellPermutations A) : ℝ :=
  ∑ v ∈ towerHiddenCards A owner opened current, realTowerCardTerm A a height ρ σ v

theorem realTowerCardTerm_eq_of_opened
    (a : ℝ) (height : TowerCard A → ℝ) (ρ : ∀ c, A c → ℝ)
    (opened : ∀ c, Finset (A c)) {σ τ : CellPermutations A}
    (h : SameOpened A opened σ τ) {v : TowerCard A}
    (hv : v ∈ towerOpenedCards A opened) :
    realTowerCardTerm A a height ρ σ v = realTowerCardTerm A a height ρ τ v := by
  unfold realTowerCardTerm
  rw [h v.1 v.2 (mem_filter.mp hv).2]

theorem realTowerOpenedValue_eq_of_sameOpened
    (owner : κ → D) (a : ℝ) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (outer : D → ℝ) (opened : ∀ c, Finset (A c))
    {σ τ : CellPermutations A} (h : SameOpened A opened σ τ) (d : D) :
    realTowerOpenedValue A owner a height ρ outer opened σ d =
      realTowerOpenedValue A owner a height ρ outer opened τ d := by
  unfold realTowerOpenedValue
  congr 1
  apply sum_congr rfl
  intro v hv
  exact realTowerCardTerm_eq_of_opened A a height ρ opened h (mem_inter.mp hv).2

/-- Exact decomposition of the original row value; no independently
chosen base or remainder value is used. -/
theorem realTowerRowValue_eq_open_pivot_hidden
    (owner : κ → D) (a : ℝ) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (outer γ : D → ℝ) (opened : ∀ c, Finset (A c))
    (current : TowerCard A) (hcurrent : current.2 ∉ opened current.1)
    {σ τ : CellPermutations A} (h : SameOpened A opened σ τ) :
    realTowerRowValue A owner a height ρ outer γ σ (owner current.1) =
      γ (owner current.1) *
        (realTowerOpenedValue A owner a height ρ outer opened τ (owner current.1) +
          realTowerCardTerm A a height ρ σ current +
            realTowerHiddenValue A owner a height ρ opened current σ) := by
  have hc : current ∈ towerRowCards A owner (owner current.1) \ towerOpenedCards A opened := by
    simpa only [mem_sdiff, towerRowCards, towerOpenedCards, mem_filter, mem_univ,
      true_and, and_true, eq_self_iff_true, true_and] using hcurrent
  have hsplit := sum_inter_add_sum_sdiff
    (towerRowCards A owner (owner current.1)) (towerOpenedCards A opened)
    (realTowerCardTerm A a height ρ σ)
  have hpivot := sum_erase_add
    (towerRowCards A owner (owner current.1) \ towerOpenedCards A opened)
    (realTowerCardTerm A a height ρ σ) hc
  have hbase := realTowerOpenedValue_eq_of_sameOpened A owner a height ρ outer opened h
    (owner current.1)
  unfold realTowerOpenedValue at hbase
  unfold realTowerRowValue realTowerHiddenValue towerHiddenCards realTowerOpenedValue
  rw [← hsplit]
  rw [← hpivot]
  rw [← hbase]
  ring

theorem realTowerCardTerm_nonneg {a : ℝ} (ha : 0 < a)
    (height : TowerCard A → ℝ) (ρ : ∀ c, A c → ℝ)
    (hρ : ∀ c u, 0 ≤ ρ c u) (σ : CellPermutations A) (v : TowerCard A) :
    0 ≤ realTowerCardTerm A a height ρ σ v :=
  mul_nonneg (Real.rpow_pos_of_pos ha _).le (hρ _ _)

theorem realTowerHiddenValue_nonneg
    (owner : κ → D) {a : ℝ} (ha : 0 < a) (height : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (hρ : ∀ c u, 0 ≤ ρ c u)
    (opened : ∀ c, Finset (A c)) (current : TowerCard A) (σ : CellPermutations A) :
    0 ≤ realTowerHiddenValue A owner a height ρ opened current σ :=
  sum_nonneg (fun v _ => realTowerCardTerm_nonneg A ha height ρ hρ σ v)

#print axioms realTowerOpenedValue_eq_of_sameOpened
#print axioms realTowerRowValue_eq_open_pivot_hidden
#print axioms realTowerHiddenValue_nonneg

end LambertDigits.MultiValue.Model.Exponential
