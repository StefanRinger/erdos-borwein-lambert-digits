import LambertDigits.Pisot.Transfer.GeneralSpectrum

/-! # A direct finite spectral certificate

`thm:rate-pisot`: a supplied finite eigenbasis yields the full
spectral certificate by explicit matrix arithmetic. The bound is a
finite sum of inverse-matrix entry norms, not an operator supremum.
-/
noncomputable section
open Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Matrix
namespace LambertDigits.Pisot.Rates
variable {q : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- A literal finite majorant for every row of the inverse matrix. -/
def inverseMatrixBound (U : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖U⁻¹ i j‖

theorem inverseMatrixBound_nonneg (U : Matrix (Fin q) (Fin q) ℂ) :
    0 ≤ inverseMatrixBound U := by
  apply Finset.sum_nonneg
  intro i hi
  exact Finset.sum_nonneg (fun j hj => norm_nonneg _)

theorem matrixEigenCoordinates_le_inverseMatrixBound
    (U : Matrix (Fin q) (Fin q) ℂ) (x : Fin q → ℝ) (i : Fin q) :
    ‖matrixEigenCoordinates U x i‖ ≤ inverseMatrixBound U * ‖x‖ := by
  change ‖∑ j, U⁻¹ i j * (x j : ℂ)‖ ≤ _
  calc
    _ ≤ ∑ j, ‖U⁻¹ i j * (x j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖U⁻¹ i j‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
    _ = (∑ j, ‖U⁻¹ i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ inverseMatrixBound U * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Finset.single_le_sum (fun j hj =>
        Finset.sum_nonneg (fun k hk => norm_nonneg _)) (Finset.mem_univ i)

/-- The actual spectral data, constructed directly from the finite
matrix and conjugate bounds. No existential certificate is selected. -/
def finiteSpectralData {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (e : Fin q → ℝ)
    (U : Matrix (Fin q) (Fin q) ℂ) (hU : U.det ≠ 0)
    (z : Fin q → ℂ) (i₀ : Fin q)
    (heig : ∀ i, complexMatrixMap A (U.col i) = z i • U.col i)
    (hz₀ : z i₀ = (β : ℂ)) (hcol₀ : U.col i₀ = complexifyVector e)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hstable : ∀ i, i ≠ i₀ → ‖z i‖ ≤ ρ) :
    PisotSpectralData A β := by
  let coordinate := distinguishedEigenCoordinate U i₀
  let M := inverseMatrixBound U
  let s := (univ : Finset (Fin q)).erase i₀
  let C := M * ∑ i ∈ s, ‖U.col i‖
  have hM : 0 ≤ M := inverseMatrixBound_nonneg U
  have hC : 0 ≤ C := mul_nonneg hM (sum_nonneg (fun _ _ => norm_nonneg _))
  have he : realMatrixMap A e = β • e := by
    have hh := congrArg realPartVector (heig i₀)
    rw [hcol₀, hz₀, ← realMatrixMap_realPart, realPartVector_complexify,
      realPartVector_smul_complexify] at hh
    simpa only [Complex.ofReal_re] using hh
  have hcoef (x : Fin q → ℝ) (i : Fin q) :
      ‖matrixEigenCoordinates U x i‖ ≤ M * ‖x‖ :=
    matrixEigenCoordinates_le_inverseMatrixBound U x i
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
  have hdecay : ∀ k : ℕ, ∀ x : Fin q → ℝ,
      ‖realMatrixOrbit A (x - coordinate x • e) k‖ ≤ C * ρ ^ k * ‖x‖ := by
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
      _ ≤ ∑ i ∈ s, (M * ‖x‖) * ρ ^ k * ‖U.col i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hzi : ‖z i‖ ≤ ρ := hstable i (mem_erase.mp hi).1
        have hzpow : ‖z i‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hzi k
        calc
          _ ≤ ‖(matrixEigenCoordinates U x i * z i ^ k) • U.col i‖ := realPartVector_norm_le _
          _ = ‖matrixEigenCoordinates U x i‖ * ‖z i‖ ^ k * ‖U.col i‖ := by
            rw [norm_smul, norm_mul, norm_pow]
          _ ≤ (M * ‖x‖) * ρ ^ k * ‖U.col i‖ := by
            gcongr
            exact hcoef x i
          _ = _ := by ring
      _ = C * ρ ^ k * ‖x‖ := by
        rw [← Finset.mul_sum]
        dsimp [C]
        ring
  refine ⟨⟨e,coordinate,C,hC,he,?_⟩,ρ,hρ0,hρ1,hdecay⟩
  intro k x
  calc
    _ ≤ C * ρ ^ k * ‖x‖ := hdecay k x
    _ ≤ C * 1 * ‖x‖ := by
      gcongr
      exact pow_le_one₀ hρ0.le hρ1.le
    _ = _ := by ring

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.inverseMatrixBound_nonneg
#print axioms LambertDigits.Pisot.Rates.matrixEigenCoordinates_le_inverseMatrixBound
#print axioms LambertDigits.Pisot.Rates.finiteSpectralData
