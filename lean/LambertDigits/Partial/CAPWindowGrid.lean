

import LambertDigits.Partial.CAPWindowCounts
import LambertDigits.NumberFields.Galois.ResonanceWindowLattice
import LambertDigits.Pairs.Arithmetic.UnitWindowGrid
import LambertDigits.Partial.ActiveWindowTransfer

/-! # CAP windows on the exact time grid

The physical half-width is rH. The source window starting at rx has
center ceil(n/a)+x+H in the original time variable. Its Poisson kernel
carries exactly the phase of this center modulo t/gcd(r,t).
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Galois.CAPWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveField PartiallyActiveWindowTransfer

/-- The actual joint FinL target kernel, evaluated at an r-grid window. -/
theorem targetKernel_fromPair (t r C L c H : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
    (w : Fin L → ℝ) (h : ℤ) :
    targetKernel (t := t) r C L Y η s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H L a x)
      (theta c w h (r * H)) =
      windowExp t r c L ((coverIndex a.val s.val + x.val + H) %
        LambertDigits.Binary.phasePeriod r t) w h (r * H) := by
  let v : {v // v ∈ windowStarts (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (2 * H)} :=
    ⟨(a.val, x.val), mem_product.mpr ⟨a.property, x.property⟩⟩
  have hh := poissonExpression_eq_windowExp (t := t) r C L c
    ((coverIndex a.val s.val + x.val + H) % LambertDigits.Binary.phasePeriod r t)
    (r * H) Y η s
    (WindowLattice.physicalStart r hr (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H v) w h
    (by simpa only [WindowLattice.physicalStart, v, Nat.cast_mul] using
      lattice_phase r t (coverIndex a.val s.val) x.val H)
  simpa only [targetKernel, WindowLattice.fromPair, WindowLattice.code, v] using hh

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The same grid window is literally the original CAP source sum at
center ceil(n/a)+x+H; no phase or source classes are averaged away. -/
theorem fullWindowChar_fromPair (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r C L H : ℕ) (hr : 0 < r) (Y η : ℝ) (s : Fin (Q Y))
    (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
    (h : ℤ) :
    fullWindowChar d.activeOmegaData r C L Y η s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H L a x)
      (theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)) =
      ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L (r * H)
          (coverIndex a.val n + x.val + H)) := by
  let v : {v // v ∈ windowStarts (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (2 * H)} :=
    ⟨(a.val, x.val), mem_product.mpr ⟨a.property, x.property⟩⟩
  have hh := fullWindowChar_eq_cap d sites k hk r C L (r * H) Y η s
    (fun n => coverIndex a.val n + x.val + H) h
    (WindowLattice.physicalStart r hr (words Y η)
      (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H v)
    (by intro n hn; dsimp only [WindowLattice.physicalStart, v]; ring)
  simpa only [WindowLattice.fromPair, WindowLattice.code, v] using hh

#print axioms lattice_phase
#print axioms targetKernel_fromPair
#print axioms fullWindowChar_fromPair
end LambertDigits.NumberFields.Galois.CAPWindow
