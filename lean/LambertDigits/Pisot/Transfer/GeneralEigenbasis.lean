import LambertDigits.Pisot.Transfer.Basis
import LambertDigits.Pisot.Transfer.CompanionMatrixSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # The actual eigenbasis of every matrix in Theorem
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical Matrix

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false

theorem IsPisotMatrix.real_root {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) : Polynomial.aeval β A.charpoly = 0 := by
  apply Complex.ofReal_injective
  have hh := Polynomial.aeval_algHom_apply
    (Complex.ofRealHom.toIntAlgHom) β A.charpoly
  change Complex.ofRealHom (Polynomial.aeval β A.charpoly) = 0
  exact hh.symm.trans hA.2.2.1

theorem IsPisotMatrix.isIntegral {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) : IsIntegral ℤ β :=
  ⟨A.charpoly, A.charpoly_monic, hA.real_root⟩

theorem IsPisotMatrix.charpoly_eq_minpoly {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β) :
    A.charpoly = minpoly ℤ β := by
  have hd := minpoly.isIntegrallyClosed_dvd hA.isIntegral hA.real_root
  have hr := (minpoly.irreducible hA.isIntegral).dvd_symm hA.2.1 hd
  exact Polynomial.eq_of_monic_of_associated A.charpoly_monic
    (minpoly.monic hA.isIntegral) (associated_of_dvd_dvd hr hd)

theorem IsPisotMatrix.isPisot {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) : IsPisot β := by
  refine ⟨hA.1, hA.isIntegral, ?_⟩
  simpa only [← hA.charpoly_eq_minpoly] using hA.2.2.2

theorem IsPisotMatrix.degree {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) : q = pisotDegree β := by
  rw [pisotDegree, ← hA.charpoly_eq_minpoly, Matrix.charpoly_natDegree_eq_dim]
  simp

theorem IsPisotMatrix.det_ne_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) : A.det ≠ 0 := by
  rw [Matrix.det_eq_sign_charpoly_coeff, hA.charpoly_eq_minpoly]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (integer_minpoly_coeff_zero_ne_zero hA.isIntegral (lt_trans zero_lt_one hA.1).ne')

theorem exists_real_eigenvector {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (hroot : Polynomial.aeval β A.charpoly = 0) :
    ∃ e : Fin q → ℝ, e ≠ 0 ∧ realMatrixMap A e = β • e := by
  have he : Module.End.HasEigenvalue (realMatrixMap A) β := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, realMatrixMap,
      Matrix.charpoly_toLin', Matrix.charpoly_map]
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq] using hroot
  obtain ⟨e,he⟩ := he.exists_hasEigenvector
  exact ⟨e,he.2,he.apply_eq_smul⟩

theorem exists_complex_eigenvector {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (z : ℂ)
    (hroot : Polynomial.aeval z A.charpoly = 0) :
    ∃ e : Fin q → ℂ, Module.End.HasEigenvector (complexMatrixMap A) z e := by
  have he : Module.End.HasEigenvalue (complexMatrixMap A) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, complexMatrixMap,
      Matrix.charpoly_toLin', Matrix.charpoly_map]
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq] using hroot
  exact he.exists_hasEigenvector

theorem complexMatrixMap_complexify {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℝ) :
    complexMatrixMap A (complexifyVector x) = complexifyVector (realMatrixMap A x) := by
  ext i
  simp [complexMatrixMap, realMatrixMap, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

/-- A genuine complex eigenbasis, with a real nonzero expanding column. -/
theorem IsPisotMatrix.exists_eigenbasis {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β) :
    ∃ (e : Fin q → ℝ) (U : Matrix (Fin q) (Fin q) ℂ)
      (z : Fin q → ℂ) (i₀ : Fin q),
      e ≠ 0 ∧ U.det ≠ 0 ∧
      (∀ i, complexMatrixMap A (U.col i) = z i • U.col i) ∧
      z i₀ = (β : ℂ) ∧ U.col i₀ = complexifyVector e ∧
      ∀ i, i ≠ i₀ → ‖z i‖ < 1 := by
  have hq := hA.degree
  subst q
  obtain ⟨z,hzinj,hzroot,i₀,hz₀,hstable⟩ := pisot_distinct_roots hA.isPisot
  obtain ⟨e,hene,he⟩ := exists_real_eigenvector A β hA.real_root
  have hroot (i) : Polynomial.aeval (z i) A.charpoly = 0 := by
    rw [hA.charpoly_eq_minpoly]; exact hzroot i
  choose w hw using fun i => exists_complex_eigenvector A (z i) (hroot i)
  let v : Fin (pisotDegree β) → (Fin (pisotDegree β) → ℂ) :=
    fun i => if i = i₀ then complexifyVector e else w i
  have hv (i) : Module.End.HasEigenvector (complexMatrixMap A) (z i) (v i) := by
    by_cases hi : i = i₀
    · subst i
      simp only [v, if_pos rfl, hz₀]
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · rw [complexMatrixMap_complexify, he]
        ext j
        simp [Complex.real_smul]
      · intro hzero
        apply hene
        have hh := congrArg realPartVector hzero
        simpa only [realPartVector_complexify, map_zero] using hh
    · simpa only [v, if_neg hi] using hw i
  let U : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℂ := fun j i => v i j
  have hcol (i) : U.col i = v i := rfl
  have hU : U.det ≠ 0 := by
    apply (Matrix.isUnit_iff_isUnit_det U).mp _ |>.ne_zero
    exact Matrix.linearIndependent_cols_iff_isUnit.mp
      (Module.End.eigenvectors_linearIndependent' (complexMatrixMap A) z hzinj v hv)
  refine ⟨e,U,z,i₀,hene,hU,?_,hz₀,?_,hstable⟩
  · intro i
    exact (hv i).apply_eq_smul
  · simp only [hcol,v,if_pos rfl]

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.IsPisotMatrix.isPisot
#print axioms LambertDigits.Pisot.Transfer.IsPisotMatrix.det_ne_zero
#print axioms LambertDigits.Pisot.Transfer.IsPisotMatrix.exists_eigenbasis
