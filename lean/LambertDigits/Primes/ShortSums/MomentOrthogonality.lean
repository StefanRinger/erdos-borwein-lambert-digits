import LambertDigits.Primes.ShortSums.MomentExpansion
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Orthogonality: finite frequency energy and the torus integral

The measure is explicitly the normalized product Haar measure.
This theorem is an identity, not a mean-value estimate.
-/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators ComplexConjugate

namespace LambertDigits.Primes.ShortSums

/-- Normalized Haar measure, with mass one in each torus coordinate. -/
def torusHaar (D : Type*) [Fintype D] : Measure (UnitAddTorus D) :=
  Measure.pi (fun _ : D => AddCircle.haarAddCircle)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance torusHaar_probability (D : Type*) [Fintype D] :
    IsProbabilityMeasure (torusHaar D) := by
  unfold torusHaar
  infer_instance

/-- The existing L² orthonormality in the required integral form. -/
theorem integral_mFourier_mul_conj {D : Type*} [Fintype D] (m n : D → ℤ) :
    (∫ α : UnitAddTorus D,
      UnitAddTorus.mFourier m α * conj (UnitAddTorus.mFourier n α) ∂torusHaar D) =
        if m = n then 1 else 0 := by
  classical
  simpa only [torusHaar, MeasureTheory.MeasureSpace.pi, volume,
    UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp, eq_comm] using
    (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := D))) n m

/-- Finite energy identity for arbitrary frequencies, including repetitions. -/
theorem integral_fourier_energy_complex {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) :
    (∫ α : UnitAddTorus D,
      (∑ i : I, UnitAddTorus.mFourier (f i) α) *
        conj (∑ i : I, UnitAddTorus.mFourier (f i) α) ∂torusHaar D) =
      (((Finset.univ : Finset (I × I)).filter (fun ij => f ij.1 = f ij.2)).card : ℂ) := by
  classical
  have hexpand (α : UnitAddTorus D) :
      (∑ i : I, UnitAddTorus.mFourier (f i) α) *
        conj (∑ i : I, UnitAddTorus.mFourier (f i) α) =
      ∑ ij : I × I, UnitAddTorus.mFourier (f ij.1) α *
        conj (UnitAddTorus.mFourier (f ij.2) α) := by
    simp only [Fintype.sum_prod_type, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hint (ij : I × I) : Integrable
      (fun α : UnitAddTorus D => UnitAddTorus.mFourier (f ij.1) α *
        conj (UnitAddTorus.mFourier (f ij.2) α)) (torusHaar D) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (UnitAddTorus.mFourier (f ij.1)).continuous.mul
      (Complex.continuous_conj.comp (UnitAddTorus.mFourier (f ij.2)).continuous)
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun ij _ => hint ij)]
  simp_rw [integral_mFourier_mul_conj]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Real squared-norm version of the same exact identity. -/
theorem integral_fourier_energy {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) :
    (∫ α : UnitAddTorus D,
      ‖∑ i : I, UnitAddTorus.mFourier (f i) α‖ ^ (2 : ℕ) ∂torusHaar D) =
      (((Finset.univ : Finset (I × I)).filter (fun ij => f ij.1 = f ij.2)).card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.sq_norm, Complex.mul_conj, Complex.ofReal_natCast] using
    integral_fourier_energy_complex f

#print axioms integral_mFourier_mul_conj
#print axioms integral_fourier_energy_complex
#print axioms integral_fourier_energy

end LambertDigits.Primes.ShortSums
