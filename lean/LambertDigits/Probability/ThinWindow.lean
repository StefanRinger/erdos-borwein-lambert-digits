import LambertDigits.Probability.AffineField
import LambertDigits.Probability.SingleWindow

/-!
# The thin zero row of the affine permutation example

An actual singleton-window family with q windows in q² cells. Its density
is 1/q. The selection is fixed entirely in advance and its overlap is one;
only a uniformly positive density is missing.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable (q : ℕ) [Fact q.Prime]

/-- The zero row, deterministically chosen in advance. -/
def affineZeroRow : Finset (Fin (q * q)) :=
  univ.image (fun a : Fin q => finProdFinEquiv (affineZero q, a))

@[simp] theorem affine_zero_row_card : (affineZeroRow q).card = q := by
  unfold affineZeroRow
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)

theorem affine_zero_row_nonempty : (affineZeroRow q).Nonempty := by
  exact ⟨finProdFinEquiv (affineZero q, affineZero q),
    Finset.mem_image.mpr ⟨affineZero q, Finset.mem_univ _, rfl⟩⟩

/-- The window mass is exactly 1/q of the entire cell field. -/
theorem affine_zero_row_density : ((affineZeroRow q).card : ℝ) / (q * q : ℕ) =
    1 / (q : ℝ) := by
  rw [affine_zero_row_card]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  push_cast
  field_simp

/-- The full window scheme satisfies every geometric window condition;
its positive density 1/q depends on the array size, however. -/
def affineZeroRowsSchema (P : Law (Fin q → Fin q)) :
    WindowScheme (affineField q P) 1 (1 / (q : ℝ)) 1 := by
  let W := singleWindowScheme (affineField q P) (affineZeroRow q)
    (Nat.mul_pos (Fact.out : q.Prime).pos (Fact.out : q.Prime).pos)
  exact {
    window := W.window
    distinct := W.distinct
    density := by
      intro s
      have h := W.density s
      change ((affineZeroRow q).card : ℝ) / (q * q : ℕ) * (q * q : ℕ) ≤
        ((singleWindowFamily (affineZeroRow q)).card : ℝ) at h
      change 1 / (q : ℝ) * (q * q : ℕ) ≤
        ((singleWindowFamily (affineZeroRow q)).card : ℝ)
      rw [affine_zero_row_density q] at h
      exact h
    overlap := W.overlap
    singleHits := W.singleHits }

@[simp] theorem affine_zero_rows_schema_card (P : Law (Fin q → Fin q)) :
    ((affineZeroRowsSchema q P).window ()).card = q := by
  change (singleWindowFamily (affineZeroRow q)).card = q
  simp

/-- Every zero-row cell is hit with certainty under an actual permutation
support. This statement concerns the image law itself. -/
theorem affine_zero_row_n_one (P : Law (Fin q → Fin q))
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x)
    (a : Fin (q * q)) (ha : a ∈ affineZeroRow q)
    (y : path (q * q) q) (hy : (affineField q P).P () y ≠ 0) : N y a = 1 := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
  exact affine_field_zero_row_one q P hperm z y hy

/-- The mean absolute Poisson error of the thin family remains exactly positive. -/
theorem affine_zero_rows_schema_error_pi (P : Law (Fin q → Fin q))
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x) :
    (affineField q P).windowError (affineZeroRowsSchema q P)
      (fun _ _ => 1) (fun _ => Real.pi) = 1 + Real.exp (-2) := by
  have hJ := Nat.mul_pos (Fact.out : q.Prime).pos (Fact.out : q.Prime).pos
  exact (affineField q P).single_window_middle_error_pi (affineZeroRow q) hJ
    (affine_zero_row_nonempty q) (affine_zero_row_n_one q P hperm)

/-- In particular, this error is greater than one at every array size. -/
theorem affine_zero_rows_schema_error_gt_one (P : Law (Fin q → Fin q))
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x) :
    1 < (affineField q P).windowError (affineZeroRowsSchema q P)
      (fun _ _ => 1) (fun _ => Real.pi) := by
  rw [affine_zero_rows_schema_error_pi q P hperm]
  exact lt_add_of_pos_right _ (Real.exp_pos _)

#print axioms affineZeroRowsSchema
#print axioms affine_zero_rows_schema_error_pi
end LambertDigits.Probability
