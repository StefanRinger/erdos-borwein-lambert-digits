

import LambertDigits.Partial.CAPCircleAggregation
import LambertDigits.NumberFields.Galois.ResonanceResidueClassesField
import LambertDigits.NumberFields.Galois.WindowStartSelection
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceVectorTest

/-! # Fixed absolute starting phases and the CAP Poisson character -/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Poisson.Hits
open scoped BigOperators Topology NNReal Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.CAPWindow
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveField CAPCircle

def windowExp (t r c L ψ : ℕ) (w : Fin L → ℝ) (h : ℤ) (J : ℕ) : ℂ :=
  Complex.exp (∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ξ : Fin L,
    (CAPCircle.physicalRate t r L ψ (j, ξ) : ℂ) *
      (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * CAPCircle.physicalJump c w (j, ξ)) - 1))

theorem windowExp_eq_poisson_window (t r c L ψ : ℕ) (w : Fin L → ℝ) (h : ℤ) (J : ℕ) :
    windowExp t r c L ψ w h J = Complex.exp
      (∑ i ∈ LambertDigits.Binary.poissonColumnWindow (Fin L) J,
        (CAPCircle.physicalRate t r L ψ i : ℂ) *
          (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * CAPCircle.physicalJump c w i) - 1)) := by
  simp only [windowExp, LambertDigits.Binary.poissonColumnWindow, sum_product]

theorem target_at_window {t : ℕ} (r C L : ℕ) (Y η : ℝ) (R : ℕ) (s : Fin (Q Y))
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R})
    (j : Fin R) (ξ : Fin L) :
    ResidueClassField.target (t := t) r C L Y η s
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) R v)
          (finProdFinEquiv (j, ξ))) =
      ResidueClassTargets.target r t L (coverIndex v.val.1 s.val) (v.val.2 + j.val + 1) ξ := by
  simp [ResidueClassField.target, windowWithMarks, encodedWindow, windowCell]

theorem target_phase (t r L n0 start ψ J : ℕ) (i : Fin (2 * J)) (ξ : Fin L)
    (hstart : Int.ModEq (t : ℤ) ((r : ℤ) * n0 + start) ((r : ℤ) * ψ - J)) :
    ResidueClassTargets.target r t L n0 (start + i.val + 1) ξ =
      (CAPCircle.physicalRate t r L ψ (offset J i, ξ) : ℝ) := by
  have hh : Int.ModEq (t : ℤ) ((r * n0 + (start + i.val + 1) : ℕ) : ℤ)
      (offset J i + (r : ℤ) * ψ) := by
    convert hstart.add_right ((i.val : ℤ) + 1) using 1 <;>
      simp only [offset, Nat.cast_add, Nat.cast_mul, Nat.cast_one] <;> ring
  have hi : Nat.ModEq t (r * ξ.val) (r * n0 + (start + i.val + 1)) ↔
      Int.ModEq (t : ℤ) (offset J i + (r : ℤ) * ψ) ((r : ℤ) * ξ.val) := by
    constructor
    · intro hn
      have hz := Int.natCast_modEq_iff.mpr hn
      push_cast at hz
      exact hh.symm.trans hz.symm
    · intro hz
      apply Int.natCast_modEq_iff.mp
      convert (hh.trans hz).symm using 1 <;> push_cast <;> rfl
  have hnonneg : 0 ≤ (t : ℝ) / r / L := by positivity
  unfold ResidueClassTargets.target CAPCircle.physicalRate
  by_cases hp : Nat.ModEq t (r * ξ.val) (r * n0 + (start + i.val + 1))
  · simp [hp, hi.mp hp, Real.coe_toNNReal _ hnonneg, div_mul_eq_div_div]
  · have hn : ¬Int.ModEq (t : ℤ) (offset J i + (r : ℤ) * ψ) ((r : ℤ) * ξ.val) :=
      fun h => hp (hi.mpr h)
    simp [hp, hn]

theorem poissonExpression_eq_windowExp {t : ℕ} (r C L c ψ J : ℕ) (Y η : ℝ)
    (s : Fin (Q Y))
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J)})
    (w : Fin L → ℝ) (h : ℤ)
    (hstart : Int.ModEq (t : ℤ) ((r : ℤ) * coverIndex v.val.1 s.val + v.val.2)
      ((r : ℤ) * ψ - J)) :
    Complex.exp (∑ j : Fin ((2 * J) * L),
      (ResidueClassField.target (t := t) r C L Y η s
        ((windowWithMarks (encodedWindow (words Y η)
          (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v)) j) : ℂ) *
        (Complex.exp (Complex.I * (theta c w h J j : ℂ)) - 1)) =
        windowExp t r c L ψ w h J := by
  unfold windowExp
  congr 1
  calc
    _ = ∑ i : Fin (2 * J) × Fin L,
        (ResidueClassField.target (t := t) r C L Y η s
          (windowWithMarks (encodedWindow (words Y η)
            (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v)
              (finProdFinEquiv i)) : ℂ) *
        (Complex.exp (Complex.I * (theta c w h J (finProdFinEquiv i) : ℂ)) - 1) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = ∑ i : Fin (2 * J), ∑ ξ : Fin L,
        (CAPCircle.physicalRate t r L ψ (offset J i, ξ) : ℂ) *
          (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * CAPCircle.physicalJump c w (offset J i, ξ)) - 1) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro ξ hξ
      rw [target_at_window, target_phase t r L _ _ ψ J i ξ hstart]
      simp only [theta, Equiv.symm_apply_apply]
      have he (x : ℝ) : Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) =
          LambertDigits.Digits.Laws.phaseChar x := by
        rw [mul_comm]
        exact LambertDigits.Digits.Laws.expI_two_pi x
      rw [he]
    _ = _ := sum_offsets J (fun j => ∑ ξ : Fin L,
      (CAPCircle.physicalRate t r L ψ (j, ξ) : ℂ) *
        (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * CAPCircle.physicalJump c w (j, ξ)) - 1))

theorem poissonKernel_eq_windowExp {t : ℕ} (r C L c ψ J : ℕ) (Y η : ℝ)
    (s : Fin (Q Y))
    (F : LambertDigits.Probability.ReadField (Fin (Q Y)) (cellCount r C Y η * L) (LambertDigits.Additive.Model.TameModel.k C Y))
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J)})
    (w : Fin L → ℝ) (h : ℤ)
    (hstart : Int.ModEq (t : ℤ) ((r : ℤ) * coverIndex v.val.1 s.val + v.val.2)
      ((r : ℤ) * ψ - J)) :
    F.poissonKernel s
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v))
      (ResidueClassField.target (t := t) r C L Y η) (theta c w h J) =
        windowExp t r c L ψ w h J := by
  exact poissonExpression_eq_windowExp r C L c ψ J Y η s v w h hstart

theorem absolute_phase_to_target (r t n0 start ψ J : ℕ)
    (h : Int.ModEq ((r * LambertDigits.Binary.phasePeriod r t : ℕ) : ℤ)
      ((r : ℤ) * n0 + start) ((r : ℤ) * ψ - J)) :
    Int.ModEq (t : ℤ) ((r : ℤ) * n0 + start) ((r : ℤ) * ψ - J) :=
  h.of_dvd (by exact_mod_cast LambertDigits.Binary.dvd_mul_phasePeriod r t)

end LambertDigits.NumberFields.Galois.CAPWindow

#print axioms LambertDigits.NumberFields.Galois.CAPWindow.vectorTest_eq_window_sum
#print axioms LambertDigits.NumberFields.Galois.CAPWindow.poissonKernel_eq_windowExp
