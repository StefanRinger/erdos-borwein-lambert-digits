import LambertDigits.Additive.Model.Definitions

/-! # The source set T from Component 3 of Theorem.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

def T (n : ℕ) : Prop :=
  Squarefree n ∨ ∃ r : ℕ, Odd r ∧ Squarefree r ∧ n = 4 * r

def Tcount (N : ℕ) : ℕ := ((Icc 1 N).filter T).card

def HT (w : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Icc 1 m).filter fun n => T n ∧ shift w n = m).card

def fourShift (w : ℕ → ℕ) : ℤ := (w 4 : ℤ) - 1

def HplusZ (z : ℤ) : ℕ := LambertDigits.Arithmetic.Model.Hplus z.toNat

end LambertDigits.Additive.Model
