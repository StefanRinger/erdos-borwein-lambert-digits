import LambertDigits.NumberFields.Galois.CAPCircleCoordinates
import LambertDigits.NumberFields.Galois.ResonanceWindowLattice
import LambertDigits.Poisson.Hits.WindowCharacteristic

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.CAPWindow
/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def offset (J : ℕ) (i : Fin (2 * J)) : ℤ := (i.val : ℤ) + 1 - J

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem sum_offsets {E : Type*} [AddCommMonoid E] (J : ℕ) (f : ℤ → E) :
    (∑ i : Fin (2 * J), f (offset J i)) = ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), f j := by
  apply sum_bij (fun i _ => offset J i)
  · intro i hi
    have hi := i.isLt
    simp only [offset, mem_Ioc]
    omega
  · intro i hi j hj hij
    apply Fin.ext
    unfold offset at hij
    omega
  · intro z hz
    have hz' := mem_Ioc.mp hz
    let i : Fin (2 * J) := ⟨(z + J - 1).toNat, by omega⟩
    refine ⟨i, mem_univ _, ?_⟩
    dsimp only [offset, i]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ z + J - 1)]
    ring
  · intro i hi
    rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def theta (c : ℕ) {L : ℕ} (w : Fin L → ℝ) (h : ℤ) (J : ℕ)
    (i : Fin ((2 * J) * L)) : ℝ :=
  2 * Real.pi * ((h : ℝ) * CAPCircle.physicalJump c w
    (offset J (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem lattice_phase (r t n0 x H : ℕ) :
    Int.ModEq (t : ℤ) ((r : ℤ) * n0 + r * x)
      ((r : ℤ) * ((n0 + x + H) % LambertDigits.Binary.phasePeriod r t : ℕ) - r * H) := by
  have hn := ((Nat.mod_modEq (n0 + x + H) (LambertDigits.Binary.phasePeriod r t)).symm.mul_left' r).of_dvd
    (LambertDigits.Binary.dvd_mul_phasePeriod r t)
  have hz := Int.natCast_modEq_iff.mpr hn
  push_cast at hz
  convert hz.sub_right ((r : ℤ) * H) using 1 <;> push_cast <;> ring

end LambertDigits.NumberFields.Galois.CAPWindow
