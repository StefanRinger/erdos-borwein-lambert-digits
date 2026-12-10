import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.UnitCircleModel
import LambertDigits.NumberFields.Binary.Law.ResonanceULimitTargets
import LambertDigits.Pairs.Arithmetic.UnitWindowGrid

/-! # Finite original U-windows and their exact initial phases -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter MeasureTheory LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Binary.Law.UnitCircle
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
def windowRate (r R ψ : ℕ) (j : ℤ) (γ : Fin ((c ^ r) ^ R)) : ℝ :=
  (t : ℝ) / r * d.classDensity r R γ.val (d.phaseIndex (-(r : ℤ) * ψ - j))

/-- the original conditional pair interface.
-/
def windowExponent (r R ψ : ℕ) (h : ℤ) (J : ℕ) : ℂ :=
  ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ γ : Fin ((c ^ r) ^ R),
    (windowRate d r R ψ j γ : ℂ) *
      (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((γ.val : ℝ) * (c : ℝ) ^ (-j))) - 1)

/-- the original conditional pair interface.
-/
def windowExp (r R ψ : ℕ) (h : ℤ) (J : ℕ) : ℂ :=
  Complex.exp (windowExponent d r R ψ h J)

/-- the original conditional pair interface.
-/
def theta (r R : ℕ) (h : ℤ) (J : ℕ) : Fin ((2 * J) * ((c ^ r) ^ R)) → ℝ :=
  CAPWindow.theta c (fun γ : Fin ((c ^ r) ^ R) => (γ.val : ℝ)) h J

/-- the original conditional pair interface.
-/
theorem target_at_window (r C R : ℕ) (Y η : ℝ) (W : ℕ) (s : Fin (Q Y))
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) W})
    (i : Fin W) (γ : Fin ((c ^ r) ^ R)) :
    PartiallyActiveUField.limitTarget d r C R Y η s
      (windowWithMarks (encodedWindow (words Y η)
        (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) W v)
          (finProdFinEquiv (i, γ))) =
      (t : ℝ) / r * d.classDensity r R γ.val
        (d.phaseIndex (-(r : ℤ) * coverIndex v.val.1 s.val - (v.val.2 + i.val + 1))) := by
  simp [PartiallyActiveUField.limitTarget, ListData.jointTarget,
    PartiallyActiveClassField.limitTarget, PartiallyActiveClassField.limitRate,
    PartiallyActiveClassField.physicalCell, windowWithMarks,
    encodedWindow, windowCell]

/-- the original conditional pair interface.
-/
theorem target_phase (r R n0 start ψ J : ℕ) (i : Fin (2 * J))
    (γ : Fin ((c ^ r) ^ R))
    (hstart : Int.ModEq (t : ℤ) ((r : ℤ) * n0 + start) ((r : ℤ) * ψ - J)) :
    (t : ℝ) / r * d.classDensity r R γ.val
      (d.phaseIndex (-(r : ℤ) * n0 - (start + i.val + 1))) =
      windowRate d r R ψ (CAPWindow.offset J i) γ := by
  have hh := (hstart.add_right ((i.val : ℤ) + 1)).neg
  have he : Int.ModEq (t : ℤ) (-(r : ℤ) * n0 - (start + i.val + 1))
      (-(r : ℤ) * ψ - CAPWindow.offset J i) := by
    change Int.ModEq (t : ℤ) (-(r : ℤ) * n0 - (start + i.val + 1))
      (-(r : ℤ) * ψ - ((i.val : ℤ) + 1 - J))
    convert hh using 1 <;> ring
  unfold windowRate PartiallyActiveData.phaseIndex
  rw [he]

/-- the original conditional pair interface.
-/
theorem poissonExpression_eq_windowExp (r C R ψ J : ℕ) (Y η : ℝ)
    (s : Fin (Q Y))
    (v : {v // v ∈ windowStarts (words Y η)
      (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J)})
    (h : ℤ)
    (hstart : Int.ModEq (t : ℤ) ((r : ℤ) * coverIndex v.val.1 s.val + v.val.2)
      ((r : ℤ) * ψ - J)) :
    Complex.exp (∑ j : Fin ((2 * J) * ((c ^ r) ^ R)),
      (PartiallyActiveUField.limitTarget d r C R Y η s
        (windowWithMarks (encodedWindow (words Y η)
          (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v) j) : ℂ) *
        (Complex.exp (Complex.I * (theta (c := c) r R h J j : ℂ)) - 1)) =
      windowExp d r R ψ h J := by
  unfold windowExp windowExponent
  congr 1
  calc
    _ = ∑ i : Fin (2 * J) × Fin ((c ^ r) ^ R),
        (PartiallyActiveUField.limitTarget d r C R Y η s
          (windowWithMarks (encodedWindow (words Y η)
            (r * LambertDigits.Additive.Model.TameParameters.x0 C Y) (r * ell Y) (2 * J) v)
              (finProdFinEquiv i)) : ℂ) *
        (Complex.exp (Complex.I * (theta (c := c) r R h J (finProdFinEquiv i) : ℂ)) - 1) :=
      (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    _ = ∑ i : Fin (2 * J), ∑ γ : Fin ((c ^ r) ^ R),
        (windowRate d r R ψ (CAPWindow.offset J i) γ : ℂ) *
          (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((γ.val : ℝ) *
            (c : ℝ) ^ (-CAPWindow.offset J i))) - 1) := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro γ hγ
      rw [target_at_window, target_phase d r R _ _ ψ J i γ hstart]
      simp only [theta, CAPWindow.theta, Equiv.symm_apply_apply, CAPCircle.physicalJump]
      have he (x : ℝ) : Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) =
          LambertDigits.Digits.Laws.phaseChar x := by
        rw [mul_comm]
        exact LambertDigits.Digits.Laws.expI_two_pi x
      rw [he]
    _ = _ := CAPWindow.sum_offsets J (fun j => ∑ γ : Fin ((c ^ r) ^ R),
      (windowRate d r R ψ j γ : ℂ) *
        (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((γ.val : ℝ) * (c : ℝ) ^ (-j))) - 1))

/-- the original conditional pair interface.
-/
theorem targetKernel_fromPair (r C R H : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
    (F : LambertDigits.Probability.ReadField (Fin (Q Y)) (cellCount r C Y η * ((c ^ r) ^ R))
      (LambertDigits.Additive.Model.TameModel.k C Y)) (h : ℤ) :
    F.poissonKernel s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x)
      (PartiallyActiveUField.limitTarget d r C R Y η) (theta (c := c) r R h (r * H)) =
      windowExp d r R ((coverIndex a.val s.val + x.val + H) %
        LambertDigits.Binary.phasePeriod r t) h (r * H) := by
  let v : {v // v ∈ windowStarts (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (2 * H)} :=
    ⟨(a.val, x.val), mem_product.mpr ⟨a.property, x.property⟩⟩
  have hh := poissonExpression_eq_windowExp d r C R
    ((coverIndex a.val s.val + x.val + H) % LambertDigits.Binary.phasePeriod r t)
    (r * H) Y η s
    (WindowLattice.physicalStart r hr (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H v) h
    (by simpa only [WindowLattice.physicalStart, v, Nat.cast_mul] using
      CAPWindow.lattice_phase r t (coverIndex a.val s.val) x.val H)
  exact hh

end LambertDigits.NumberFields.Binary.Law.UnitCircle
