import LambertDigits.Pisot.Transfer.GeneralProjection
import LambertDigits.Pisot.Transfer.TorusEvenOdd

/-!
# The expanding projection is unchanged by positive matrix powers

Only the original matrix is assumed to be Pisot. The normalized limit
for the powered matrix is obtained along the genuine cofinal subsequence
`m*n` of the original normalized orbit. In particular, no irreducibility
or Pisot hypothesis for the powered characteristic polynomial is added.
-/

noncomputable section
open Filter LambertDigits.Pisot.Geometry LambertDigits.Averages.MatrixCore
open scoped Classical Matrix Topology

namespace LambertDigits.Pisot.Transfer

theorem normalized_mulVec_tendsto_expandingPart {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) :
    Tendsto (fun n : ℕ => (β ^ n)⁻¹ •
      ((A.map (Int.castRingHom ℝ)) ^ n *ᵥ intVectorCast v))
      atTop (𝓝 (expandingPart A β v)) := by
  obtain ⟨D⟩ := hA.exists_spectralData
  rw [D.expandingPart_eq hA.1]
  simpa only [realMatrixOrbit_eq_mulVec_pow] using
    D.normalized_tendsto hA.1 (intVectorCast v)

/-- Positive powers leave the expanding projection unchanged. No Pisot
condition on `A^m` is needed for this limit identity. -/
theorem expandingPart_pow {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    expandingPart (A ^ m) (β ^ m) v = expandingPart A β v := by
  have hmn : Tendsto (fun n : ℕ => m * n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    refine eventually_atTop.mpr ⟨b, fun n hn => ?_⟩
    exact hn.trans (Nat.le_mul_of_pos_left n (by omega))
  have hlim := (normalized_mulVec_tendsto_expandingPart hA v).comp hmn
  have hp : Tendsto (fun n : ℕ => ((β ^ m) ^ n)⁻¹ •
      (((A ^ m).map (Int.castRingHom ℝ)) ^ n *ᵥ intVectorCast v))
      atTop (𝓝 (expandingPart A β v)) := by
    simpa only [Function.comp_def, Matrix.map_pow, ← pow_mul] using hlim
  exact hp.limUnder_eq

theorem expandingPart_sq {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) :
    expandingPart (A ^ 2) (β ^ 2) v = expandingPart A β v :=
  expandingPart_pow hA v (by decide : 1 ≤ (2 : ℕ))

/-- The base in the scalar series is still `β^m`; precisely its
expanding vector is identified with the original projection of the same v. -/
theorem matrixSeriesPoint_pow {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) (u : ℕ → ℤ)
    {m : ℕ} (hm : 1 ≤ m) :
    matrixSeriesPoint (A ^ m) (β ^ m) v u =
      LambertDigits.Pisot.Geometry.torusQuotient (LambertDigits.Pisot.Geometry.betaSeries (β ^ m) u • expandingPart A β v) := by
  rw [matrixSeriesPoint, expandingPart_pow hA v hm]

/-- The exact squared-matrix series orbit is the even subsequence of the
original matrix orbit at the same projected series point. -/
theorem matrixOrbit_square_series {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) (u : ℕ → ℤ) :
    matrixOrbit (A ^ 2) (matrixSeriesPoint (A ^ 2) (β ^ 2) v u) =
      fun n => matrixOrbit A
        (LambertDigits.Pisot.Geometry.torusQuotient (LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) u • expandingPart A β v))
        (2 * n) := by
  rw [matrixSeriesPoint_pow hA v u (by decide : 1 ≤ (2 : ℕ)),
    matrixOrbit_double_eq_square]

theorem haarGeneric_matrixOrbit_square_series {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) (u : ℕ → ℤ)
    (h : LambertDigits.Pisot.Geometry.HaarGeneric
      (matrixOrbit (A ^ 2) (matrixSeriesPoint (A ^ 2) (β ^ 2) v u))) :
    LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A
      (LambertDigits.Pisot.Geometry.torusQuotient (LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) u • expandingPart A β v))) := by
  apply haarGeneric_matrixOrbit_of_square A hA.det_ne_zero
  rwa [matrixSeriesPoint_pow hA v u (by decide : 1 ≤ (2 : ℕ))] at h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.normalized_mulVec_tendsto_expandingPart
#print axioms LambertDigits.Pisot.Transfer.expandingPart_pow
#print axioms LambertDigits.Pisot.Transfer.matrixSeriesPoint_pow
#print axioms LambertDigits.Pisot.Transfer.matrixOrbit_square_series
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_matrixOrbit_square_series
