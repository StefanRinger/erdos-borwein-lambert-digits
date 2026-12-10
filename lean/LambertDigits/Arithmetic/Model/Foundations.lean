import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The literal counting functions of the plus case

Paper: `thm:omega-unconditional` (Theorem 4.1), lines 43–98.
Sources and heights start at 1. Real endpoints are implemented by
the natural floor. All later density statements have Y ≥ 1.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Arithmetic.Model

def omega (n : ℕ) : ℕ := ArithmeticFunction.cardDistinctFactors n

def hPlus (n : ℕ) : ℕ := n + omega n

def Hplus (m : ℕ) : ℕ :=
  ((Icc 1 m).filter fun n => hPlus n = m).card

noncomputable def prefixCount (p : ℕ → Prop) (x : ℝ) : ℕ := by
  classical
  exact ((Icc 1 ⌊x⌋₊).filter p).card

noncomputable def dyadicCount (p : ℕ → Prop) (Y : ℝ) : ℕ := by
  classical
  exact ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter p).card

def V (x : ℝ) : ℕ := prefixCount (fun m => Hplus m = 0) x

def Vdyadic (Y : ℝ) : ℕ := dyadicCount (fun m => Hplus m = 0) Y

def Mtwo (x : ℝ) : ℕ := prefixCount (fun m => 2 ≤ Hplus m) x

def F (x : ℝ) : ℕ :=
  (((Icc 1 ⌊x⌋₊) ×ˢ (Icc 1 ⌊x⌋₊)).filter
    fun p => p.1 < p.2 ∧ hPlus p.1 = hPlus p.2).card

theorem source_le_height (n : ℕ) : n ≤ hPlus n := Nat.le_add_right _ _

theorem Hplus_eq_zero_iff (m : ℕ) :
    Hplus m = 0 ↔ ∀ n : ℕ, 1 ≤ n → hPlus n ≠ m := by
  simp only [Hplus, card_eq_zero, filter_eq_empty_iff, mem_Icc]
  constructor
  · intro h n hn heq
    exact h ⟨hn, heq ▸ source_le_height n⟩ heq
  · intro h n hn
    exact h n hn.1

theorem prefixCount_mono (p : ℕ → Prop) {x y : ℝ} (hxy : x ≤ y) :
    prefixCount p x ≤ prefixCount p y := by
  classical
  apply card_le_card
  intro m hm
  simp only [mem_filter, mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans (Nat.floor_mono hxy)⟩, hm.2⟩

end LambertDigits.Arithmetic.Model
