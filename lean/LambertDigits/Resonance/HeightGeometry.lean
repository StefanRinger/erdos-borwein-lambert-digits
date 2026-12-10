import LambertDigits.Resonance.HeightSelection
import LambertDigits.Resonance.CoverageSites
import LambertDigits.MultiValue.Model.Exponential.FullCards

/-! # Exact heights on a single residue class -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model.Exponential

abbrev Height := MultiCard (0 : Fin 1)

/-- A cell with its surviving positions and the outside counts. The size
is the logarithm of the exponential weight, hence the negative height. -/
structure Strip (α : Type*) (P : Grid) where
  j : α → ℕ
  V : α → ℕ
  residue : ℕ
  b : ℝ
  injective : Function.Injective j
  same : ∀ i, j i % P.t = residue
  inside : ∀ i, b ≤ P.M - (j i : ℝ) * P.r ∧ P.M - (j i : ℝ) * P.r < b + P.H

variable {α : Type*} {P : Grid} (U : Strip α P)

namespace Strip

def offset (i : α) : ℤ := ((U.j i / P.t : ℕ) : ℤ) * P.r - U.V i

def size (a : Height) : ℝ := P.t * (a.pivotHeight : ℝ) - (U.residue : ℝ) * P.r

def count (a : Height) (i : α) : ℕ := cardCounts (U.offset i) a 0

def arg (a : Height) (i : α) : ℕ := U.count a i + U.V i

def Central (a : Height) : Prop :=
  U.b - 2 * P.H ≤ U.size a ∧ U.size a < U.b + P.H

theorem exact_size (i : α) (a : Height) :
    (P.t : ℝ) * (↑(U.offset i + a.pivotHeight) + (U.V i : ℝ)) -
      (U.j i : ℝ) * P.r = U.size a := by
  have h : (U.residue : ℝ) + P.t * ((U.j i / P.t : ℕ) : ℝ) = U.j i := by
    exact_mod_cast ((U.same i) ▸ Nat.mod_add_div (U.j i) P.t :
      U.residue + P.t * (U.j i / P.t) = U.j i)
  unfold size offset
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination (P.r : ℝ) * h

theorem count_cast (i : α) (a : Height) (ha : ValidCard (U.offset i) a) :
    (U.count a i : ℝ) = ((U.offset i + a.pivotHeight : ℤ) : ℝ) := by
  simp only [count, cardCounts, dite_true, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg ha]

theorem size_eq (i : α) (a : Height) (ha : ValidCard (U.offset i) a) :
    (P.t : ℝ) * U.arg a i - (U.j i : ℝ) * P.r = U.size a := by
  rw [arg, Nat.cast_add, U.count_cast i a ha, U.exact_size]

theorem actual_size (i : α) (z : Fin 1 → ℕ) :
    U.size (cardOfCounts 0 (U.offset i) z) =
      (P.t : ℝ) * ((z 0 : ℝ) + U.V i) - (U.j i : ℝ) * P.r := by
  rw [← U.size_eq _ _ (cardOfCounts_valid _ _ _), arg, count, cardCounts_cardOfCounts,
    Nat.cast_add]

structure Regular (μ v : ℝ) : Prop where
  h : P.Valid
  center : P.M = P.t * (μ + v)
  spread : ∀ i, |(U.V i : ℝ) - v| ≤ P.L₀
  lower : 3 * (P.H : ℝ) + P.L₀ ≤ μ / 2
  scale : 6 * (P.H : ℝ) * (P.H + 2 * (P.L₀ : ℝ)) ≤ 7 * μ
  pos : 0 < μ

variable {U} {μ v : ℝ} (h : U.Regular μ v)
include h

theorem central_bounds {a : Height} (ha : U.Central a) (i : α) :
    μ / 2 ≤ ((U.offset i + a.pivotHeight : ℤ) : ℝ) ∧
    μ + v - 3 * P.H ≤ ((U.offset i + a.pivotHeight : ℤ) : ℝ) + U.V i ∧
    ((U.offset i + a.pivotHeight : ℤ) : ℝ) + U.V i ≤ μ + v + P.H := by
  have ht : (1 : ℝ) ≤ P.t := by exact_mod_cast h.h.ht
  have hpos : (0 : ℝ) < P.t := by linarith
  have hm := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) P.H) ht
  obtain ⟨u,w⟩ := U.inside i
  rw [h.center] at u w
  have he := U.exact_size i a
  have hl : μ + v - 3 * P.H ≤ ((U.offset i + a.pivotHeight : ℤ) : ℝ) + U.V i := by
    apply le_of_mul_le_mul_left _ hpos
    linarith [ha.1]
  refine ⟨by linarith [(abs_le.mp (h.spread i)).2, h.lower], hl, ?_⟩
  apply le_of_mul_le_mul_left _ hpos
  linarith [ha.2]

theorem valid {a : Height} (ha : U.Central a) (i : α) : ValidCard (U.offset i) a := by
  have hf := (half_pos h.pos).le.trans (central_bounds h ha i).1
  unfold ValidCard
  exact_mod_cast hf

theorem range_arg {a : Height} (ha : U.Central a) (i : α) :
    μ + v - 3 * P.H ≤ (U.arg a i : ℝ) ∧ (U.arg a i : ℝ) ≤ μ + v + P.H := by
  rw [arg, Nat.cast_add, U.count_cast i a (valid h ha i)]
  exact (central_bounds h ha i).2

theorem arg_injective {a : Height} (ha : U.Central a) : Function.Injective (U.arg a) := by
  intro i j he
  apply U.injective
  have hi := U.size_eq i a (valid h ha i)
  rw [he] at hi
  have hr : (0 : ℝ) < P.r := by exact_mod_cast h.h.hr
  have eq : (U.j i : ℝ) = U.j j := by
    apply mul_right_cancel₀ hr.ne'
    linarith [U.size_eq j a (valid h ha j)]
  exact_mod_cast eq

end Strip
end LambertDigits.Resonance.Lattice
