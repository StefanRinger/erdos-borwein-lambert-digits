import LambertDigits.Pisot.Transfer.SpectralStrip
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Actual spectral decomposition of the Pisot companion matrix

The complex embeddings of the existing simple number field provide q
distinct roots. Their power vectors are the columns of an invertible
Vandermonde matrix. The nondistinguished part has a uniformly bounded
forward orbit.
-/

noncomputable section
open Finset LambertDigits.Pisot.Geometry
open scoped Classical Matrix

namespace LambertDigits.Pisot.Transfer

/-- All conjugates, with their exact degree, distinguished real root,
and contraction of every other root. -/
theorem pisot_distinct_roots {β : ℝ} (hβ : IsPisot β) :
    ∃ z : Fin (pisotDegree β) → ℂ, Function.Injective z ∧
      (∀ i, Polynomial.aeval (z i) (minpoly ℤ β) = 0) ∧
      ∃ i₀ : Fin (pisotDegree β), z i₀ = (β : ℂ) ∧
        ∀ i, i ≠ i₀ → ‖z i‖ < 1 := by
  have hI : IsIntegral ℚ β := hβ.2.1.tower_top
  letI : Fintype (PisotField β →ₐ[ℚ] ℂ) :=
    IntermediateField.fintypeOfAlgHomAdjoinIntegral ℚ hI
  have hcard : Fintype.card (PisotField β →ₐ[ℚ] ℂ) = pisotDegree β := by
    rw [Fintype.card_eq_nat_card, pisotDegree_eq_rat_minpoly hβ.2.1]
    exact IntermediateField.card_algHom_adjoin_integral ℚ hI
      (minpoly.irreducible hI).separable (IsAlgClosed.splits _)
  let E : (PisotField β →ₐ[ℚ] ℂ) ≃ Fin (pisotDegree β) := Fintype.equivFinOfCardEq hcard
  let z : Fin (pisotDegree β) → ℂ := fun i => E.symm i (pisotGenerator β)
  have hzinj : Function.Injective z := by
    intro i j hij
    apply E.symm.injective
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    have hx' : x = β := Set.mem_singleton_iff.mp hx
    subst x
    exact hij
  have hzroot (i : Fin (pisotDegree β)) : Polynomial.aeval (z i) (minpoly ℤ β) = 0 := by
    have hh := minpoly.aeval_algHom ℤ ((E.symm i).restrictScalars ℤ) (pisotGenerator β)
    change Polynomial.aeval (z i) (minpoly ℤ (pisotGenerator β)) = 0 at hh
    simpa only [minpoly_pisotGenerator] using hh
  let i₀ := E (pisotRealEmbedding β)
  have hz₀ : z i₀ = (β : ℂ) := by
    simp only [z, i₀, Equiv.symm_apply_apply, pisotRealEmbedding_generator]
  refine ⟨z, hzinj, hzroot, i₀, hz₀, ?_⟩
  intro i hi
  apply hβ.2.2 (z i) (hzroot i)
  intro hh
  exact hi (hzinj (hh.trans hz₀.symm))

variable {q : ℕ}

def complexifyVector : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℂ) where
  toFun x i := (x i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]

def realPartVector : (Fin q → ℂ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun x i := (x i).re
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]

@[simp] theorem complexifyVector_apply (x : Fin q → ℝ) (i : Fin q) :
    complexifyVector x i = (x i : ℂ) := rfl

@[simp] theorem realPartVector_apply (x : Fin q → ℂ) (i : Fin q) :
    realPartVector x i = (x i).re := rfl

@[simp] theorem realPartVector_complexify (x : Fin q → ℝ) :
    realPartVector (complexifyVector x) = x := by ext i; simp

theorem realPartVector_norm_le (x : Fin q → ℂ) : ‖realPartVector x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  change ‖(x i).re‖ ≤ ‖x‖
  exact (Complex.abs_re_le_norm (x i)).trans (norm_le_pi_norm x i)

theorem realPartVector_smul_complexify (c : ℂ) (x : Fin q → ℝ) :
    realPartVector (c • complexifyVector x) = c.re • x := by
  ext i
  simp [Complex.mul_re]

def complexMatrixMap (A : Matrix (Fin q) (Fin q) ℤ) :
    (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) :=
  Matrix.toLin' (A.map (Int.castRingHom ℂ))

def complexMatrixOrbit (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℂ) (k : ℕ) : Fin q → ℂ := (complexMatrixMap A ^ k) x

theorem realMatrixMap_realPart (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℂ) :
    realMatrixMap A (realPartVector x) = realPartVector (complexMatrixMap A x) := by
  ext i
  simp [realMatrixMap, complexMatrixMap, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Complex.mul_re]

theorem realMatrixOrbit_realPart (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℂ) (k : ℕ) :
    realMatrixOrbit A (realPartVector x) k = realPartVector (complexMatrixOrbit A x k) := by
  induction k with
  | zero => simp [realMatrixOrbit, complexMatrixOrbit]
  | succ k ih =>
    rw [realMatrixOrbit_succ, ih, realMatrixMap_realPart]
    simp only [complexMatrixOrbit, pow_succ', Module.End.mul_apply]

theorem complexMatrixOrbit_eigen (A : Matrix (Fin q) (Fin q) ℤ)
    (z : ℂ) (e : Fin q → ℂ) (he : complexMatrixMap A e = z • e) (k : ℕ) :
    complexMatrixOrbit A e k = z ^ k • e := by
  induction k with
  | zero => simp [complexMatrixOrbit]
  | succ k ih =>
    change (complexMatrixMap A ^ (k + 1)) e = _
    rw [pow_succ', Module.End.mul_apply]
    change complexMatrixMap A (complexMatrixOrbit A e k) = _
    rw [ih, map_smul, he, smul_smul, pow_succ]

theorem realMatrixOrbit_realPart_eigen_smul
    (A : Matrix (Fin q) (Fin q) ℤ) (z c : ℂ) (e : Fin q → ℂ)
    (he : complexMatrixMap A e = z • e) (k : ℕ) :
    realMatrixOrbit A (realPartVector (c • e)) k =
      realPartVector ((c * z ^ k) • e) := by
  rw [realMatrixOrbit_realPart]
  change realPartVector ((complexMatrixMap A ^ k) (c • e)) = _
  rw [map_smul]
  change realPartVector (c • complexMatrixOrbit A e k) = _
  rw [complexMatrixOrbit_eigen A z e he, smul_smul]

def matrixEigenCoordinates (U : Matrix (Fin q) (Fin q) ℂ) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℂ) :=
  ((Matrix.toLin' U⁻¹).restrictScalars ℝ).comp complexifyVector

def distinguishedEigenCoordinate (U : Matrix (Fin q) (Fin q) ℂ) (i₀ : Fin q) :
    (Fin q → ℝ) →ₗ[ℝ] ℝ :=
  (Complex.reLm.comp (LinearMap.proj i₀)).comp (matrixEigenCoordinates U)

theorem matrixEigenCoordinates_decomposition
    (U : Matrix (Fin q) (Fin q) ℂ) (hU : U.det ≠ 0) (x : Fin q → ℝ) :
    (∑ i, matrixEigenCoordinates U x i • U.col i) = complexifyVector x := by
  have hsum (c : Fin q → ℂ) : (∑ i, c i • U.col i) = U *ᵥ c := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum]
  change U *ᵥ (U⁻¹ *ᵥ complexifyVector x) = complexifyVector x
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU),
    Matrix.one_mulVec]

/-- A concrete complex eigenbasis gives the required real bounded
complement. Taking real parts removes any need to establish separately
that the distinguished complex coefficient is real. -/
theorem stableSplit_of_complexEigenbasis
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (e : Fin q → ℝ)
    (U : Matrix (Fin q) (Fin q) ℂ) (hU : U.det ≠ 0)
    (z : Fin q → ℂ) (i₀ : Fin q)
    (heig : ∀ i, complexMatrixMap A (U.col i) = z i • U.col i)
    (hz₀ : z i₀ = (β : ℂ)) (hcol₀ : U.col i₀ = complexifyVector e)
    (hstable : ∀ i, i ≠ i₀ → ‖z i‖ ≤ 1) :
    Nonempty (StableEigenlinesDecomposition A β) := by
  let coordinate := distinguishedEigenCoordinate U i₀
  let M := ‖(matrixEigenCoordinates U).toContinuousLinearMap‖
  let s := (univ : Finset (Fin q)).erase i₀
  let C := M * ∑ i ∈ s, ‖U.col i‖
  have hM : 0 ≤ M := norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (sum_nonneg (fun _ _ => norm_nonneg _))
  have he : realMatrixMap A e = β • e := by
    have hh := congrArg realPartVector (heig i₀)
    rw [hcol₀, hz₀, ← realMatrixMap_realPart, realPartVector_complexify,
      realPartVector_smul_complexify] at hh
    simpa only [Complex.ofReal_re] using hh
  have hcoef (x : Fin q → ℝ) (i : Fin q) :
      ‖matrixEigenCoordinates U x i‖ ≤ M * ‖x‖ := by
    apply (norm_le_pi_norm (matrixEigenCoordinates U x) i).trans
    exact (matrixEigenCoordinates U).toContinuousLinearMap.le_opNorm x
  have hcoord (x : Fin q → ℝ) : coordinate x = (matrixEigenCoordinates U x i₀).re := rfl
  have hresidual (x : Fin q → ℝ) :
      x - coordinate x • e = ∑ i ∈ s, realPartVector (matrixEigenCoordinates U x i • U.col i) := by
    have hsum : (∑ i, realPartVector (matrixEigenCoordinates U x i • U.col i)) = x := by
      rw [← map_sum, matrixEigenCoordinates_decomposition U hU, realPartVector_complexify]
    have hfirst : realPartVector (matrixEigenCoordinates U x i₀ • U.col i₀) = coordinate x • e := by
      rw [hcol₀, realPartVector_smul_complexify, hcoord]
    have hh : (∑ i ∈ s, realPartVector (matrixEigenCoordinates U x i • U.col i)) +
        coordinate x • e = x := by
      rw [← hfirst]
      change (∑ i ∈ univ.erase i₀, realPartVector (matrixEigenCoordinates U x i • U.col i)) +
        realPartVector (matrixEigenCoordinates U x i₀ • U.col i₀) = x
      rw [Finset.sum_erase_add _ _ (mem_univ _)]
      exact hsum
    exact (eq_sub_iff_add_eq.mpr hh).symm
  refine ⟨⟨e, coordinate, C, hC, he, ?_⟩⟩
  intro k x
  have horbit : realMatrixOrbit A (x - coordinate x • e) k =
      ∑ i ∈ s, realPartVector ((matrixEigenCoordinates U x i * z i ^ k) • U.col i) := by
    rw [hresidual]
    change (realMatrixMap A ^ k) (∑ i ∈ s, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    exact realMatrixOrbit_realPart_eigen_smul A (z i) (matrixEigenCoordinates U x i)
      (U.col i) (heig i) k
  rw [horbit]
  calc
    _ ≤ ∑ i ∈ s, ‖realPartVector ((matrixEigenCoordinates U x i * z i ^ k) • U.col i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (M * ‖x‖) * ‖U.col i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hzi : ‖z i‖ ≤ 1 := hstable i (mem_erase.mp hi).1
      have hzpow : ‖z i‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hzi
      calc
        _ ≤ ‖(matrixEigenCoordinates U x i * z i ^ k) • U.col i‖ := realPartVector_norm_le _
        _ = ‖matrixEigenCoordinates U x i‖ * ‖z i‖ ^ k * ‖U.col i‖ := by
          rw [norm_smul, norm_mul, norm_pow]
        _ ≤ (M * ‖x‖) * 1 * ‖U.col i‖ := by
          gcongr
          exact hcoef x i
        _ = _ := by ring
    _ = C * ‖x‖ := by
      rw [← Finset.mul_sum]
      dsimp [C]
      ring

theorem pisot_companion_stableSplit {β : ℝ} (hβ : IsPisot β) :
    Nonempty (StableEigenlinesDecomposition (companionMatrix (minpoly ℤ β)) β) := by
  obtain ⟨z, hzinj, hzroot, i₀, hz₀, hstable⟩ := pisot_distinct_roots hβ
  let U := (Matrix.vandermonde z)ᵀ
  have hU : U.det ≠ 0 := by
    rw [show U.det = (Matrix.vandermonde z).det from Matrix.det_transpose _]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hzinj
  have hcol (i : Fin (pisotDegree β)) : U.col i = powerVector (pisotDegree β) (z i) := rfl
  apply stableSplit_of_complexEigenbasis (q := pisotDegree β) (companionMatrix (minpoly ℤ β)) β
    (powerVector (pisotDegree β) β) U hU z i₀
  · intro i
    rw [hcol]
    exact companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ.2.1)
      (z i) (hzroot i)
  · exact hz₀
  · rw [hcol, hz₀]
    ext i
    simp [powerVector]
  · exact fun i hi => (hstable i hi).le

/-- The complete alphabet bound for every Pisot companion matrix.
No spectral hypothesis remains in this theorem. -/
theorem pisot_cubeTorusWords_growth {β : ℝ} (hβ : IsPisot β)
    (J : ℕ) (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ θ : Fin (pisotDegree β) → ℝ,
      ((cubeTorusWords (companionMatrix (minpoly ℤ β)) J hJ θ r).card : ℝ) ≤
        C * ((pisotDegree β : ℝ) * r + 1) ^ pisotDegree β * β ^ r := by
  obtain ⟨D⟩ := pisot_companion_stableSplit hβ
  exact cubeTorusWords_growth_of_stableSplit _ β hβ.1 D J hJ

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.pisot_distinct_roots
#print axioms LambertDigits.Pisot.Transfer.realMatrixOrbit_realPart_eigen_smul
#print axioms LambertDigits.Pisot.Transfer.pisot_companion_stableSplit
#print axioms LambertDigits.Pisot.Transfer.pisot_cubeTorusWords_growth
