import LambertDigits.Pairs.Arithmetic.CountingWindowDefinitions
import LambertDigits.Pairs.Arithmetic.UnitCircleWindow

/-! # Every Fourier direction of the actual marked source vector -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.PartiallyActiveUWindowTransfer
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredMarkedRatesAt (r R H ψ : ℕ)
    (i : Fin ((2 * (r * H)) * ((c ^ r) ^ R))) :
    (centeredMarkedRates d r R H ψ i : ℝ) =
      (t : ℝ) / r * d.classDensity r R (finProdFinEquiv.symm i).2.val
        (d.phaseIndex (-(r : ℤ) * ψ -
          CAPWindow.offset (r * H) (finProdFinEquiv.symm i).1)) := rfl

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredCountGrid (r C R H : ℕ) (hr : 0 < r) (Y η : ℝ)
    (n : ℕ) (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)}) :
    (fun i => fullCellCount d r C R Y η n
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x i)) =
      centeredMarkedCounts d r R H (coverIndex a.val n + x.val + H) := by
  funext i
  rw [WindowLattice.fromPair, WindowLattice.code, fullCellCount_at_window]
  simp only [WindowLattice.physicalStart, centeredMarkedCounts, CAPWindow.offset]
  congr 1
  push_cast
  ring

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
All real Fourier directions are retained, rather than only the circle
frequencies used for the digit-series consequence. -/
theorem centeredWindowCharFromPair (r C R H : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) :
    fullWindowChar d r C R Y η s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x) θ =
      ∑ n ∈ classSample Y s, (sampleWeight Y s n : ℂ) *
        centeredMarkedTest d r R H θ (coverIndex a.val n + x.val + H) := by
  unfold fullWindowChar centeredMarkedTest
  apply sum_congr rfl
  intro n hn
  rw [centeredCountGrid d r C R H hr Y η n a x]

/-- Paper: prop:arith-interface (Proposition 3.3(ii)). -/
theorem centeredTargetFromPair (r C R H : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (a : {a // a ∈ words Y η})
    (x : {x // x ∈ Ioc (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y - 2 * H)})
    (θ : Fin ((2 * (r * H)) * ((c ^ r) ^ R)) → ℝ) :
    targetKernel d r C R Y η s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x) θ =
      poissonVectorCF (centeredMarkedRates d r R H
        ((coverIndex a.val s.val + x.val + H) % LambertDigits.Binary.phasePeriod r t)) θ := by
  unfold targetKernel poissonVectorCF
  rw [← Complex.exp_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have he : PartiallyActiveUField.limitTarget d r C R Y η s
      (WindowLattice.fromPair r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H ((c ^ r) ^ R) a x i) =
      (centeredMarkedRates d r R H
        ((coverIndex a.val s.val + x.val + H) % LambertDigits.Binary.phasePeriod r t) i : ℝ) := by
    obtain ⟨⟨j, γ⟩, rfl⟩ := (finProdFinEquiv :
      Fin (2 * (r * H)) × Fin ((c ^ r) ^ R) ≃
        Fin ((2 * (r * H)) * ((c ^ r) ^ R))).surjective i
    let v : {v // v ∈ windowStarts (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (2 * H)} :=
      ⟨(a.val, x.val), mem_product.mpr ⟨a.property, x.property⟩⟩
    have ht := UnitCircle.target_at_window d r C R Y η (2 * (r * H)) s
      (WindowLattice.physicalStart r hr (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) H v) j γ
    have hp := UnitCircle.target_phase d r R (coverIndex a.val s.val)
      (r * x.val)
      ((coverIndex a.val s.val + x.val + H) % LambertDigits.Binary.phasePeriod r t)
      (r * H) j γ
      (by simpa only [Nat.cast_mul] using
        CAPWindow.lattice_phase r t (coverIndex a.val s.val) x.val H)
    simp only [WindowLattice.physicalStart, v] at ht
    rw [centeredMarkedRatesAt, Equiv.symm_apply_apply]
    exact ht.trans hp

  rw [he]
  simp only [LambertDigits.Digits.Laws.expI, mul_comm Complex.I]

end LambertDigits.Pairs.Arithmetic
