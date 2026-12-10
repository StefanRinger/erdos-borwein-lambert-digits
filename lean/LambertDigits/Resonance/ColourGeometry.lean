import LambertDigits.Resonance.HeightBudget

/-! # Exact heights with an auxiliary colour count -/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Resonance.Lattice.Colour
open LambertDigits.MultiValue.Model.Exponential

abbrev Card := MultiCard (0 : Fin 2)

def tag (a : Card) : ℕ := a.otherCounts ⟨1, by decide⟩

def trueSize (a : Card) : ℝ := (a.pivotHeight : ℝ) + tag a

structure Band (α : Type*) (P : Grid) where
  j : α → ℕ
  V : α → Fin 2 → ℕ
  b : ℝ
  injective : Function.Injective j
  inside : ∀ i, b ≤ P.M - (j i : ℝ) * P.r ∧ P.M - (j i : ℝ) * P.r < b + P.H

variable {α : Type*} {P : Grid} (U : Band α P)

namespace Band

def offset (i : α) : ℤ := (P.r : ℤ) * U.j i - ((U.V i 0 : ℤ) + U.V i 1)

def size (μ m : ℝ) (a : Card) : ℝ :=
  if |(tag a : ℝ) - m| ≤ 2 * sqrt μ then trueSize a else U.b + P.H

def origin (v₁ : ℝ) : ℝ := P.M - U.b - P.H - v₁ - P.L₀

def base (v₁ : ℝ) (a : Card) : ℝ := (a.pivotHeight : ℝ) + U.origin v₁

def excess (v₁ : ℝ) (_a : Card) (i : α) : ℝ :=
  (P.r : ℝ) * U.j i - U.V i 1 - U.origin v₁

def Central (μ m : ℝ) (a : Card) : Prop :=
  U.b - 2 * P.H ≤ U.size μ m a ∧ U.size μ m a < U.b + P.H

structure Regular (μ m v₀ v₁ : ℝ) : Prop where
  valid : P.Valid
  mean : P.M = μ + v₀ + v₁
  spread₀ : ∀ i, |(U.V i 0 : ℝ) - v₀| ≤ P.L₀
  spread₁ : ∀ i, |(U.V i 1 : ℝ) - v₁| ≤ P.L₀
  margin : 8 * (P.L₀ : ℝ) ≤ P.H
  positive : 0 < μ - m
  lower : 4 * (P.H : ℝ) + 2 * sqrt μ ≤ (μ - m) / 2
  scale : 2 * (P.H : ℝ) * (3 * P.H + 4 * sqrt μ) ≤ 7 * ((μ - m) / 2)

theorem actual_size (i : α) (z : Fin 2 → ℕ) :
    trueSize (cardOfCounts 0 (U.offset i) z) =
      (z 0 : ℝ) + z 1 + U.V i 0 + U.V i 1 - (U.j i : ℝ) * P.r := by
  simp only [trueSize, tag, cardOfCounts, offset, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  ring

theorem actual_value (v₁ : ℝ) (i : α) (z : Fin 2 → ℕ) :
    U.base v₁ (cardOfCounts 0 (U.offset i) z) +
        U.excess v₁ (cardOfCounts 0 (U.offset i) z) i = (z 0 : ℝ) + U.V i 0 := by
  simp only [base, excess, cardOfCounts, offset, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  ring

end Band
end LambertDigits.Resonance.Lattice.Colour
