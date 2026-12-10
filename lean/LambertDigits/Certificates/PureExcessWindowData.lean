import LambertDigits.Certificates.PureExcessDirectTargets
import LambertDigits.Foundations.Canonical.Binary.ProxyWindowKernel
import LambertDigits.Poisson.Hits.WindowCharacteristic

/-!
# Actual windows in the physical coordinate r*n-t*omega(n)

The source, dilation function and initial residue classes are unchanged.
A physical cell z in the d-th block has absolute coordinate r*ceil(n/d)+z.
All finite original-source marks are retained in every physical window.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectWindows
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false

def windows (r G R : ℕ) (Y : ℝ) :
    Finset (Fin (R*G) → Fin (cellCount r Y (1/2)*G)) :=
  markedWindowFamily (words Y (1/2)) (r*x0 Y) (r*ell Y) R G

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

/-- Literal full positive-source fibre, not an assumed hitting limit. -/
def allCount (z : ℤ) (γ : FiniteProxyLabel d sites k₀ (phasePeriod r t)) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧
    (r : ℤ)*n-(t : ℤ)*LambertDigits.Digits.Laws.omega n=z ∧
      finiteProxyLabelHolds d sites k₀ (phasePeriod r t) n γ}

def fullCellCount (Y η : ℝ) (n : ℕ)
    (v : Fin (cellCount r Y η*size (r:=r) (t:=t) d sites k₀)) : ℕ :=
  let c := physicalCell Y η (marksCellProjection v)
  allCount d sites k₀ ((r : ℤ)*coverIndex c.1 n+c.2) (cellLabel d sites k₀ v)

def fullWindowChar (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r Y η*size (r:=r) (t:=t) d sites k₀))
    (θ : Fin R → ℝ) : ℂ :=
  ∑ n ∈ probe Y, (sampleWeight Y s n : ℂ)*
    windowVectorTest θ (fun j => fullCellCount d sites k₀ Y η n (v j))

def targetKernel (Y η : ℝ) (s : Fin (Q Y)) {R : ℕ}
    (v : Fin R → Fin (cellCount r Y η*size (r:=r) (t:=t) d sites k₀))
    (θ : Fin R → ℝ) : ℂ :=
  Complex.exp (∑ j, (target d sites k₀ Y η s (v j) : ℂ)*
    (Complex.exp (Complex.I*(θ j : ℂ))-1))

def restorationError (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r Y η*size (r:=r) (t:=t) d sites k₀) (k Y))
    (R : ℕ) (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), F.π s *
    ((∑ v ∈ markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R
        (size (r:=r) (t:=t) d sites k₀),
      ‖(arithToKernel F).windowChar s v θ-fullWindowChar d sites k₀ Y η s v θ‖) /
      (markedWindowFamily (words Y η) (r*x0 Y) (r*ell Y) R
        (size (r:=r) (t:=t) d sites k₀)).card)

def sourceError (Y : ℝ) (R : ℕ)
    (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    ((∑ v ∈ windows r (size (r:=r) (t:=t) d sites k₀) R Y,
      ‖fullWindowChar d sites k₀ Y (1/2) s v θ-
        targetKernel d sites k₀ Y (1/2) s v θ‖) /
      (windows r (size (r:=r) (t:=t) d sites k₀) R Y).card)

theorem restorationError_nonneg (Y η : ℝ)
    (F : ReadField (Fin (Q Y)) (cellCount r Y η*size (r:=r) (t:=t) d sites k₀) (k Y))
    (R : ℕ) (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) :
    0 ≤ restorationError d sites k₀ Y η F R θ :=
  sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem sourceError_nonneg (Y : ℝ) (R : ℕ)
    (θ : Fin (R*size (r:=r) (t:=t) d sites k₀) → ℝ) :
    0 ≤ sourceError d sites k₀ Y R θ :=
  sum_nonneg fun s _ => mul_nonneg (initial_weight_nonneg Y s)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))

theorem fullCellCount_at_window (Y η : ℝ) {R : ℕ} (n : ℕ)
    (v : {v // v ∈ windowStarts (words Y η) (r*x0 Y) (r*ell Y) R})
    (j : Fin (R*size (r:=r) (t:=t) d sites k₀)) :
    fullCellCount d sites k₀ Y η n
      (windowWithMarks (encodedWindow (words Y η) (r*x0 Y) (r*ell Y) R v) j) =
      allCount d sites k₀
        ((r : ℤ)*coverIndex v.val.1 n+v.val.2+(finProdFinEquiv.symm j).1.val+1)
        ((Fintype.equivFin (FiniteProxyLabel d sites k₀ (phasePeriod r t))).symm
          (finProdFinEquiv.symm j).2) := by
  simp only [fullCellCount,physicalCell,cellLabel,marks_projection_window,
    windowWithMarks,marksCellProjection,Equiv.symm_apply_apply,encodedWindow,
    windowCell,Nat.cast_add,Nat.cast_one]
  congr 1 <;> omega

end LambertDigits.Certificates.PureDirectWindows

#print axioms LambertDigits.Certificates.PureDirectWindows.fullCellCount_at_window
