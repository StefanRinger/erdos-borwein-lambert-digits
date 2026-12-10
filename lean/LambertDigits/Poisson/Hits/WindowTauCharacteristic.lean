import LambertDigits.Poisson.Hits.WindowCharacteristic
import LambertDigits.Poisson.Hits.MarksTargets

/-! # Literal transfer of the marked core coordinates to LambertDigits.Digits.Laws

The R times G flat coordinates are identified exactly with a height
and an odd mark. Neither phases nor subcells occur.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

set_option backward.isDefEq.respectTransparency false

def tauWindowTheta (R : ℕ) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (j : Fin (R * TauArray.G R)) : ℝ :=
  theta (finProdFinEquiv.symm j).1
    ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm (finProdFinEquiv.symm j).2)

@[simp] theorem tau_window_theta_pair (R : ℕ)
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ)
    (j : Fin R) (gamma : Fin (TauArray.G R)) :
    tauWindowTheta R theta (finProdFinEquiv (j, gamma)) =
      theta j ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm gamma) := by
  simp only [tauWindowTheta, Equiv.symm_apply_apply]

theorem sum_tau_coordinates {A : Type*} [AddCommMonoid A] (R : ℕ)
    (f : Fin R → LambertDigits.Digits.Laws.OddResidue R → A) :
    (∑ j : Fin (R * TauArray.G R), f (finProdFinEquiv.symm j).1
      ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm (finProdFinEquiv.symm j).2)) =
      ∑ j : Fin R, ∑ gamma : LambertDigits.Digits.Laws.OddResidue R, f j gamma := by
  calc
    _ = ∑ j : Fin R × Fin (TauArray.G R),
        f j.1 ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm j.2) :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∑ j : Fin R, ∑ gamma : Fin (TauArray.G R),
        f j ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm gamma) :=
      Fintype.sum_prod_type _
    _ = _ := by
      apply sum_congr rfl
      intro j _
      exact Fintype.sum_equiv (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm
        _ _ (fun _ => rfl)

def tauWindowHits (R m : ℕ) (j : Fin (R * TauArray.G R)) : ℕ :=
  LambertDigits.Digits.Laws.hitTau R ((finProdFinEquiv.symm j).1.val + 1)
    ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm (finProdFinEquiv.symm j).2) m

theorem window_vector_test_hit_tau (R : ℕ)
    (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) (m : ℕ) :
    windowVectorTest (tauWindowTheta R theta) (tauWindowHits R m) =
      LambertDigits.Digits.Laws.testTau R theta m := by
  unfold windowVectorTest LambertDigits.Digits.Laws.testTau tauWindowTheta tauWindowHits
  congr 1
  exact sum_tau_coordinates R
    (fun j gamma => theta j gamma * (LambertDigits.Digits.Laws.hitTau R (j.val + 1) gamma m : ℝ))

@[simp] theorem tau_cell_mark_window {J R : ℕ} (w : Fin R → Fin J)
    (j : Fin (R * TauArray.G R)) :
    TauArray.cellMark R (windowWithMarks w j) =
      (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm (finProdFinEquiv.symm j).2 := by
  simp only [TauArray.cellMark, windowWithMarks, Equiv.symm_apply_apply]

/-- The literal marked Poisson product at every prescribed window. -/
theorem kernel_poisson_tau_eq {S : Type*} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Probability.ReadField S (J * TauArray.G R) k) (s : S) (w : Fin R → Fin J)
    (pi : LambertDigits.Digits.Laws.MarkDensity) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    F.poissonKernel s (windowWithMarks w) (fun _ => TauArray.target pi R)
      (tauWindowTheta R theta) = LambertDigits.Digits.Laws.poissonTau pi R theta := by
  unfold LambertDigits.Probability.ReadField.poissonKernel LambertDigits.Digits.Laws.poissonTau TauArray.target
  simp only [tau_cell_mark_window, tauWindowTheta, LambertDigits.Digits.Laws.expI, mul_comm Complex.I]
  have he := sum_tau_coordinates R
    (fun j gamma => (pi R gamma : ℂ) * (Complex.exp ((theta j gamma : ℂ) * Complex.I) - 1))
  calc
    _ = Complex.exp (∑ j : Fin R, ∑ gamma : LambertDigits.Digits.Laws.OddResidue R,
        (pi R gamma : ℂ) * (Complex.exp ((theta j gamma : ℂ) * Complex.I) - 1)) :=
      congrArg Complex.exp he
    _ = _ := by
      rw [Complex.exp_sum]
      apply prod_congr rfl
      intro j _
      exact Complex.exp_sum _ _

theorem kernel_poisson_tau_eq_image {S : Type*} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Probability.ReadField S (J * TauArray.G R) k) (s : S)
    (V : Finset (Fin R → Fin J))
    (v : Fin (R * TauArray.G R) → Fin (J * TauArray.G R))
    (hv : v ∈ V.image (windowWithMarks (G := TauArray.G R)))
    (pi : LambertDigits.Digits.Laws.MarkDensity) (theta : Fin R → LambertDigits.Digits.Laws.OddResidue R → ℝ) :
    F.poissonKernel s v (fun _ => TauArray.target pi R) (tauWindowTheta R theta) =
      LambertDigits.Digits.Laws.poissonTau pi R theta := by
  obtain ⟨w, _, rfl⟩ := mem_image.mp hv
  exact kernel_poisson_tau_eq F s w pi theta

#print axioms window_vector_test_hit_tau
#print axioms kernel_poisson_tau_eq

end LambertDigits.Poisson.Hits
