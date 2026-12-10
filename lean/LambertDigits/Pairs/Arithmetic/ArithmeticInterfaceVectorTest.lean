import LambertDigits.Pairs.Arithmetic.UnitWindowGrid

/-! # The finite vector character in physical window coordinates

The finite window character, without a circle-method
or arithmetic correlation hypothesis.
-/
noncomputable section
open Finset Filter MeasureTheory LambertDigits.Poisson.Hits
open scoped BigOperators Topology NNReal Classical
namespace LambertDigits.NumberFields.Galois.CAPWindow
/-- Paper: cor:res-natural-conditional (Corollary 3.10), the exact
finite coordinate identity used by the original window test.
-/
theorem vectorTest_eq_window_sum (c : ℕ) {L : ℕ} (w : Fin L → ℝ) (h : ℤ) (J : ℕ)
    (counts : ℤ → Fin L → ℕ) :
    windowVectorTest (theta c w h J) (fun i =>
      counts (offset J (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
        ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ξ : Fin L,
          CAPCircle.physicalJump c w (j, ξ) * counts j ξ) := by
  unfold windowVectorTest theta
  have hcoords : (∑ i : Fin ((2 * J) * L),
      CAPCircle.physicalJump c w (offset J (finProdFinEquiv.symm i).1,
        (finProdFinEquiv.symm i).2) *
      (counts (offset J (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 : ℝ)) =
        ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ξ : Fin L,
          CAPCircle.physicalJump c w (j, ξ) * counts j ξ := by
    calc
      _ = ∑ i : Fin (2 * J) × Fin L,
          CAPCircle.physicalJump c w (offset J i.1, i.2) * counts (offset J i.1) i.2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        exact sum_offsets J (fun j => ∑ ξ : Fin L,
          CAPCircle.physicalJump c w (j, ξ) * counts j ξ)
  have hsum : (∑ i : Fin ((2 * J) * L),
      (2 * Real.pi * ((h : ℝ) * CAPCircle.physicalJump c w
        (offset J (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))) *
        (counts (offset J (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2 : ℝ)) =
      2 * Real.pi * ((h : ℝ) *
        ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ξ : Fin L,
          CAPCircle.physicalJump c w (j, ξ) * counts j ξ) := by
    rw [← hcoords]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring

  rw [hsum, LambertDigits.Digits.Laws.expI_two_pi]

end LambertDigits.NumberFields.Galois.CAPWindow
