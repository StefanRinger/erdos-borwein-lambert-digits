import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.UnitHistogram
import LambertDigits.NumberFields.Binary.Law.UnitCircleWindow
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceVectorTest

/-! # The complete U-histogram on the exact physical grid -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem fullCount_vector_eq_unit (r C R J : ℕ) (Y η : ℝ) (n m : ℕ) (h : ℤ)
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J)})
    (hcenter : r * coverIndex v.val.1 n + v.val.2 + J = r * m) :
    windowVectorTest (UnitCircle.theta (c := c) r R h J)
      (fun j => fullCellCount d r C R Y η n
        (windowWithMarks (encodedWindow (words Y η)
          (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v) j)) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R J m) := by
  have hvec : (fun j => fullCellCount d r C R Y η n
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v) j)) =
      (fun j : Fin ((2 * J) * ((c ^ r) ^ R)) => allCount d r R
        (((r * m : ℕ) : ℤ) + CAPWindow.offset J (finProdFinEquiv.symm j).1)
        (finProdFinEquiv.symm j).2) := by
    funext j
    rw [fullCellCount_at_window]
    congr 1
    have hc : (r : ℤ) * coverIndex v.val.1 n + v.val.2 + J = (r * m : ℕ) := by
      exact_mod_cast hcenter
    dsimp only [CAPWindow.offset]
    omega
  rw [hvec]
  simpa only [PartiallyActiveData.unitWindowArgument, UnitCircle.theta, CAPCircle.physicalJump] using
    CAPWindow.vectorTest_eq_window_sum c (fun γ : Fin ((c ^ r) ^ R) => (γ.val : ℝ)) h J
      (fun j γ => allCount d r R (((r * m : ℕ) : ℤ) + j) γ)

theorem fullWindowChar_fromPair (r C R H : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)}) (h : ℤ) :
    fullWindowChar d r C R Y η s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x)
      (UnitCircle.theta (c := c) r R h (r * H)) =
      ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R (r * H)
          (coverIndex a.val n + x.val + H)) := by
  let v : {v // v ∈ windowStarts (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (2 * H)} :=
    ⟨(a.val, x.val), mem_product.mpr ⟨a.property, x.property⟩⟩
  unfold fullWindowChar
  apply sum_congr rfl
  intro n hn
  congr 1
  have hh := fullCount_vector_eq_unit d r C R (r * H) Y η n
    (coverIndex a.val n + x.val + H) h
    (WindowLattice.physicalStart r hr (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H v)
    (by dsimp only [WindowLattice.physicalStart, v]; ring)
  simpa only [WindowLattice.fromPair, WindowLattice.code, v] using hh

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveUWindowTransfer
