import LambertDigits.Pisot.Transfer.GeneralEigenbasis

/-! # Uniform exponential contraction for the actual general Pisot matrix -/

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry
open scoped Classical Matrix Topology
namespace LambertDigits.Pisot.Transfer
set_option backward.isDefEq.respectTransparency false

structure PisotSpectralData {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    extends StableEigenlinesDecomposition A β where
  rho : ℝ
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  decay : ∀ k : ℕ, ∀ x : Fin q → ℝ,
    ‖realMatrixOrbit A (x - coordinate x • eigenvector) k‖ ≤ bound * rho ^ k * ‖x‖

theorem spectralData_of_complexEigenbasis {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (e : Fin q → ℝ)
    (U : Matrix (Fin q) (Fin q) ℂ) (hU : U.det ≠ 0)
    (z : Fin q → ℂ) (i₀ : Fin q)
    (heig : ∀ i, complexMatrixMap A (U.col i) = z i • U.col i)
    (hz₀ : z i₀ = (β : ℂ)) (hcol₀ : U.col i₀ = complexifyVector e)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hstable : ∀ i, i ≠ i₀ → ‖z i‖ ≤ ρ) :
    Nonempty (PisotSpectralData A β) := by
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
  refine ⟨⟨⟨e,coordinate,C,hC,he,?_⟩,ρ,hρ0,hρ1,hdecay⟩⟩
  intro k x
  calc
    _ ≤ C * ρ ^ k * ‖x‖ := hdecay k x
    _ ≤ C * 1 * ‖x‖ := by
      gcongr
      exact pow_le_one₀ hρ0.le hρ1.le
    _ = _ := by ring

theorem IsPisotMatrix.exists_spectralData {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β) :
    Nonempty (PisotSpectralData A β) := by
  obtain ⟨e,U,z,i₀,_he,hU,heig,hz₀,hcol₀,hstable⟩ := hA.exists_eigenbasis
  let f : Fin q → ℝ := fun i => if i = i₀ then 0 else ‖z i‖
  have hne : (univ : Finset (Fin q)).Nonempty := ⟨i₀,mem_univ _⟩
  let R := univ.sup' hne f
  have hR0 : 0 ≤ R := by
    have h := Finset.le_sup' f (mem_univ i₀)
    simpa only [f,if_pos rfl] using h
  have hR1 : R < 1 := by
    apply (Finset.sup'_lt_iff hne).mpr
    intro i _
    dsimp [f]
    split_ifs with hi
    · norm_num
    · exact hstable i hi
  let ρ := (R+1)/2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  apply spectralData_of_complexEigenbasis A β e U hU z i₀ heig hz₀ hcol₀ ρ hρ0 hρ1
  intro i hi
  have hh := Finset.le_sup' f (mem_univ i)
  have hf : f i = ‖z i‖ := if_neg hi
  rw [hf] at hh
  exact hh.trans (by dsimp [ρ]; linarith)

namespace PisotSpectralData
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

def expandingProjection (D : PisotSpectralData A β) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) := D.coordinate.smulRight D.eigenvector

def stableProjection (D : PisotSpectralData A β) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) := LinearMap.id - D.expandingProjection

theorem projections_add (D : PisotSpectralData A β) :
    D.expandingProjection + D.stableProjection = LinearMap.id := by
  dsimp only [stableProjection]
  abel

theorem projection_eigen (D : PisotSpectralData A β) (x : Fin q → ℝ) :
    realMatrixMap A (D.expandingProjection x) = β • D.expandingProjection x := by
  change realMatrixMap A (D.coordinate x • D.eigenvector) = β • (D.coordinate x • D.eigenvector)
  rw [map_smul,D.eigen,smul_smul,smul_smul,mul_comm]

theorem stableProjection_decay (D : PisotSpectralData A β) (x : Fin q → ℝ) (k : ℕ) :
    ‖realMatrixOrbit A (D.stableProjection x) k‖ ≤ D.bound * D.rho ^ k * ‖x‖ := D.decay k x

end PisotSpectralData
end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.IsPisotMatrix.exists_spectralData
#print axioms LambertDigits.Pisot.Transfer.PisotSpectralData.projection_eigen
