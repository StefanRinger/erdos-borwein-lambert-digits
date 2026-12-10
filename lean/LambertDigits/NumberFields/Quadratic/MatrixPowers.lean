import LambertDigits.Pisot.Transfer.GeneralProjection

/-!
# Pisot matrix adapters preserving the original ambient coordinates

A real characteristic root of the full algebraic degree identifies the
characteristic polynomial with its monic integer minimal polynomial.
This criterion applies to powers of a matrix without changing its vector
space or replacing the original integer trace vector.
-/

noncomputable section

open scoped Matrix

namespace LambertDigits.NumberFields.Quadratic

/-- Full algebraic degree turns a real characteristic root into the exact
Pisot-matrix hypothesis used by Theorem.
-/
theorem isPisotMatrix_of_real_root_degree {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hdeg : LambertDigits.Pisot.Geometry.pisotDegree β = q)
    (hroot : Polynomial.aeval β A.charpoly = 0) :
    LambertDigits.Pisot.Transfer.IsPisotMatrix A β := by
  have hchar : A.charpoly = minpoly ℤ β := by
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hβ.2.1) A.charpoly_monic
      (minpoly.isIntegrallyClosed_dvd hβ.2.1 hroot) (by
        simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
          LambertDigits.Pisot.Geometry.pisotDegree] using hdeg.ge)
  rw [LambertDigits.Pisot.Transfer.IsPisotMatrix, hchar]
  refine ⟨hβ.1, minpoly.irreducible hβ.2.1, ?_, hβ.2.2⟩
  exact minpoly.aeval_algHom ℤ (IsScalarTower.toAlgHom ℤ ℝ ℂ) β

/-- A power remains a Pisot matrix provided its Pisot eigenvalue retains
the full ambient degree. The original coordinates and integer vectors
are unchanged. -/
theorem isPisotMatrix_pow_of_degree {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (m : ℕ)
    (hβm : LambertDigits.Pisot.Geometry.IsPisot (β ^ m))
    (hdeg : LambertDigits.Pisot.Geometry.pisotDegree (β ^ m) = q) :
    LambertDigits.Pisot.Transfer.IsPisotMatrix (A ^ m) (β ^ m) := by
  apply isPisotMatrix_of_real_root_degree hβm hdeg
  obtain ⟨e, hene, he⟩ := LambertDigits.Pisot.Transfer.exists_real_eigenvector A β hA.real_root
  have heig : (A ^ m).map (Int.castRingHom ℝ) *ᵥ e = β ^ m • e := by
    rw [Matrix.map_pow]
    rw [← LambertDigits.Pisot.Transfer.realMatrixOrbit_eq_mulVec_pow]
    exact LambertDigits.Pisot.Transfer.realMatrixOrbit_eigen A β e he m
  change (A ^ m).charpoly.eval₂ (Int.castRingHom ℝ) (β ^ m) = 0
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨e, hene, ?_⟩
  simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_const_mulVec,
    heig, sub_self]

end LambertDigits.NumberFields.Quadratic

#print axioms LambertDigits.NumberFields.Quadratic.isPisotMatrix_of_real_root_degree
#print axioms LambertDigits.NumberFields.Quadratic.isPisotMatrix_pow_of_degree
