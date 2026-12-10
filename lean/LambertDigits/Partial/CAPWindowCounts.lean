

import LambertDigits.Partial.CAPWindowPhase
import LambertDigits.Partial.ActiveWindowCounts
import LambertDigits.Binary.FiniteSources

/-! # Actual complete source vectors on selected CAP windows -/
noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.CAPWindow
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveField PartiallyActiveWindowTransfer

theorem absolute_start_class {Q a n s : ℕ} (ha : 0 < a) (haQ : a ∣ Q)
    {r q : ℕ} (hqQ : q ∣ Q / a) (hns : Nat.ModEq Q n s) (start : ℕ) :
    Int.ModEq ((r * q : ℕ) : ℤ)
      ((r : ℤ) * coverIndex a n + start) ((r : ℤ) * coverIndex a s + start) := by
  have hc : Nat.ModEq q (coverIndex a n) (coverIndex a s) := by
    simpa only [Nat.add_zero] using (LambertDigits.Binary.FiniteEncoding.ceiling_source_modEq ha haQ hns 0).of_dvd hqQ
  have hz := Int.natCast_modEq_iff.mpr ((hc.mul_left' r).add_right start)
  simpa only [Nat.cast_add, Nat.cast_mul] using hz

theorem center_phase_on_class {Q a n s r q : ℕ} (hr : 0 < r) (ha : 0 < a)
    (haQ : a ∣ Q) (hqQ : q ∣ Q / a) (hns : Nat.ModEq Q n s)
    (start ψ J : ℕ)
    (hselect : Int.ModEq ((r * q : ℕ) : ℤ)
      ((r : ℤ) * coverIndex a s + start) ((r : ℤ) * ψ - J)) :
    let m := (r * coverIndex a n + start + J) / r
    r * coverIndex a n + start + J = r * m ∧ Nat.ModEq q m ψ :=
  center_eq_and_phase hr (coverIndex a n) start ψ J
    ((absolute_start_class ha haQ hqQ hns start).trans hselect)

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem fullCount_vector_eq_cap (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r C L J : ℕ) (Y η : ℝ) (n m : ℕ) (h : ℤ)
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J)})
    (hcenter : r * coverIndex v.val.1 n + v.val.2 + J = r * m) :
    windowVectorTest (theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h J)
      (fun j => fullCellCount d.activeOmegaData r C L Y η n
        (windowWithMarks (encodedWindow (words Y η)
          (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v) j)) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L J m) := by
  have hvec : (fun j => fullCellCount d.activeOmegaData r C L Y η n
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v) j)) =
      (fun j : Fin ((2 * J) * L) => allCount d.activeOmegaData r L
        (((r * m : ℕ) : ℤ) + offset J (finProdFinEquiv.symm j).1)
        (finProdFinEquiv.symm j).2) := by
    funext j
    rw [fullCellCount_at_window]
    congr 1
    have hc : (r : ℤ) * coverIndex v.val.1 n + v.val.2 + J = (r * m : ℕ) := by
      exact_mod_cast hcenter
    dsimp only [offset]
    omega
  rw [hvec]
  simpa only [PartiallyActiveData.capWindowArgument, CAPCircle.physicalJump] using
    vectorTest_eq_window_sum c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h J
      (fun j ξ => allCount d.activeOmegaData r L (((r * m : ℕ) : ℤ) + j) ξ)

theorem fullWindowChar_eq_cap (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r C L J : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (m : ℕ → ℕ) (h : ℤ)
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J)})
    (hcenter : ∀ n ∈ classSample Y s,
      r * coverIndex v.val.1 n + v.val.2 + J = r * m n) :
    fullWindowChar d.activeOmegaData r C L Y η s
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v))
      (theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h J) =
      ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L J (m n)) := by
  unfold fullWindowChar
  apply sum_congr rfl
  intro n hn
  rw [fullCount_vector_eq_cap d sites k hk r C L J Y η n (m n) h v (hcenter n hn)]

end LambertDigits.NumberFields.Galois.CAPWindow

#print axioms LambertDigits.NumberFields.Galois.CAPWindow.center_phase_on_class
#print axioms LambertDigits.NumberFields.Galois.CAPWindow.fullCount_vector_eq_cap
#print axioms LambertDigits.NumberFields.Galois.CAPWindow.fullWindowChar_eq_cap
