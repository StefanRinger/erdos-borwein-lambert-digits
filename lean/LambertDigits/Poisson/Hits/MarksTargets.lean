import LambertDigits.Poisson.Hits.MarksField
import LambertDigits.Poisson.Hits.MarksInitial
import LambertDigits.Poisson.Hits.KernelAdapter

/-!
# Prescribed intensities and their mean square

The intensity of a cell is exclusively the natural density of its
mark. The target intensity of a landing is therefore determined
before reading by the initial class and source label `(d,t)`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- The unchanged odd mark of an encoded cell. -/
def cellMark {J : ℕ} (R : ℕ) (a : Fin (J * G R)) : LambertDigits.Digits.Laws.OddResidue R :=
  (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm (finProdFinEquiv.symm a).2

/-- The prescribed target intensity π(γ), independent of s. -/
def target {J : ℕ} (π : LambertDigits.Digits.Laws.MarkDensity) (R : ℕ) (a : Fin (J * G R)) : ℝ :=
  π R (cellMark R a)

theorem target_nonneg {J : ℕ} {π : LambertDigits.Digits.Laws.MarkDensity}
    (hπ : LambertDigits.Digits.Laws.marksDensities π) (R : ℕ) (hR : 1 ≤ R)
    (a : Fin (J * G R)) : 0 ≤ target π R a :=
  hπ.nonneg R hR _

theorem target_le_one {J : ℕ} {π : LambertDigits.Digits.Laws.MarkDensity}
    (hπ : LambertDigits.Digits.Laws.marksDensities π) (R : ℕ) (hR : 1 ≤ R)
    (a : Fin (J * G R)) : target π R a ≤ 1 := by
  rw [← hπ.sum_eq_one R hR]
  exact single_le_sum (fun γ _ => hπ.nonneg R hR γ) (mem_univ (cellMark R a))

/-- The exact sum of all mark targets, with the height cell count unchanged. -/
theorem sum_target_pow (J R : ℕ) (π : LambertDigits.Digits.Laws.MarkDensity) (p : ℕ) :
    (∑ a : Fin (J * G R), (target π R a) ^ p) =
      (J : ℝ) * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ p := by
  calc
    _ = ∑ v : Fin J × Fin (G R),
        (π R ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm v.2)) ^ p :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = (J : ℝ) * ∑ γ : Fin (G R),
        (π R ((Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm γ)) ^ p := by
      simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ = _ := by
      congr 1
      exact Fintype.sum_equiv (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm
        _ _ (fun _ => rfl)

theorem sum_target (J R : ℕ) {π : LambertDigits.Digits.Laws.MarkDensity}
    (hπ : LambertDigits.Digits.Laws.marksDensities π) (hR : 1 ≤ R) :
    (∑ a : Fin (J * G R), target π R a) = J := by
  simpa only [pow_one, hπ.sum_eq_one R hR, mul_one] using sum_target_pow J R π 1

/-- The mean square for every reading field with these encoded mark
cells. The original initial weights enter through F.π_sum. -/
theorem q_target_exact {S : Type} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S (J * G R) k) (π : LambertDigits.Digits.Laws.MarkDensity) :
    F.qTarget (fun _ => target π R) =
      (J : ℝ) * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2 := by
  unfold LambertDigits.Arithmetic.Model.ReadField.qTarget
  simp only [sum_target_pow]
  rw [← sum_mul, F.π_sum, one_mul]

theorem qlambda_exact {S : Type} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Arithmetic.Model.ReadField S (J * G R) k) (π : LambertDigits.Digits.Laws.MarkDensity) :
    (arithToKernel F).Qlambda (fun _ => target π R) =
      (J : ℝ) * ∑ γ : LambertDigits.Digits.Laws.OddResidue R, (π R γ) ^ 2 :=
  q_target_exact F π

/-- The target weight of a hypothetical landing is a source label weight.
The hypothetical value read from the Poisson and remainder parts is absent
from the right side. -/
theorem target_of_landing (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (π : LambertDigits.Digits.Laws.MarkDensity) (s : Fin (Q Y)) (i : Fin (k Y))
    (a : Fin (J Y η)) :
    target π R (marksCellLift (labelCode Y η R hR s i.val) a) =
      π R (label Y R hR s
        ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1 i.val) := by
  simp [target, cellMark, marksCellLift, labelCode]

#print axioms qlambda_exact
#print axioms target_of_landing

end LambertDigits.Poisson.Hits.TauArray
