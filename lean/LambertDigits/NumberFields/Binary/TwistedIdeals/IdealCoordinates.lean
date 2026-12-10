import LambertDigits.NumberFields.Binary.TwistedIdeals.BoundaryTransport
import LambertDigits.NumberFields.Binary.TwistedIdeals.NormCongruence
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! # Actual integer and real coordinates for each nonzero integral ideal -/
noncomputable section
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable (J : (Ideal (𝓞 K))⁰)

/-- The literal inclusion identifies an integral ideal with its fractional-ideal carrier. -/
def idealFractionalMap : (J : Ideal (𝓞 K)) →ₗ[ℤ] (FractionalIdeal.mk0 K J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) where
  toFun x := ⟨(x.1 : K), by
    change (x.1 : K) ∈ (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K)
    rw [FractionalIdeal.coe_mk0]
    exact FractionalIdeal.mem_coeIdeal_of_mem _ x.2⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add (algebraMap (𝓞 K) K) x.1 y.1
  map_smul' n x := by
    apply Subtype.ext
    exact map_zsmul (algebraMap (𝓞 K) K) n x.1

/-- The inclusion into the fractional ideal is genuinely bijective. -/
theorem idealFractionalMap_bijective : Function.Bijective (idealFractionalMap K J) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply RingOfIntegers.ext
    have he := congr_arg (fun z : (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K) => (z : K)) h
    exact he
  · intro x
    have hx := x.2
    change x.1 ∈ (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K) at hx
    have hx' : (x : K) ∈ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      simpa only [FractionalIdeal.coe_mk0] using hx
    obtain ⟨y, hy, he⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx'
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- The exact integral/fractional carrier equivalence. -/
def idealFractionalEquiv : (J : Ideal (𝓞 K)) ≃ₗ[ℤ]
    (FractionalIdeal.mk0 K J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  LinearEquiv.ofBijective (idealFractionalMap K J) (idealFractionalMap_bijective K J)

/-- The ideal basis index is reindexed by the actual field degree. -/
def idealBasisIndex : Fin (finrank ℚ K) ≃ Free.ChooseBasisIndex ℤ (FractionalIdeal.mk0 K J) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← finrank_eq_card_basis (basisOfFractionalIdeal K (FractionalIdeal.mk0 K J))])

/-- The actual integer basis of the integral ideal. -/
def idealIntegerBasis : Basis (Fin (finrank ℚ K)) ℤ (J : Ideal (𝓞 K)) :=
  ((fractionalIdealBasis K (FractionalIdeal.mk0 K J)).map (idealFractionalEquiv K J).symm).reindex
    (idealBasisIndex K J).symm

/-- The matching actual real basis of the canonical ideal lattice. -/
def idealRealBasis : Basis (Fin (finrank ℚ K)) ℝ (mixedSpace K) :=
  (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J)).reindex (idealBasisIndex K J).symm

/-- Genuine integer coordinate vectors give elements of the given integral ideal. -/
def idealIntegerCoordinates : (Fin (finrank ℚ K) → ℤ) ≃ₗ[ℤ] (J : Ideal (𝓞 K)) :=
  (idealIntegerBasis K J).equivFun.symm

/-- The corresponding real linear coordinate equivalence. -/
def idealRealCoordinates : (Fin (finrank ℚ K) → ℝ) ≃L[ℝ] mixedSpace K :=
  (idealRealBasis K J).equivFunL.symm

/-- The actual coordinate element regarded as an algebraic integer. -/
def idealIntegerMap : (Fin (finrank ℚ K) → ℤ) →ₗ[ℤ] 𝓞 K :=
  ((J : Ideal (𝓞 K)).subtype.restrictScalars ℤ).comp (idealIntegerCoordinates K J).toLinearMap

/-- Every actual coordinate norm is divisible by the ideal norm. -/
theorem idealIntegerMap_norm_dvd (x : Fin (finrank ℚ K) → ℤ) :
    (Ideal.absNorm (J : Ideal (𝓞 K)) : ℤ) ∣ Algebra.norm ℤ (idealIntegerMap K J x) :=
  Ideal.absNorm_dvd_norm_of_mem (idealIntegerCoordinates K J x).2

/-- The two bases represent literally the same algebraic integers. -/
theorem idealRealBasis_eq_mixedEmbedding (i : Fin (finrank ℚ K)) :
    idealRealBasis K J i = mixedEmbedding K ((idealIntegerBasis K J i).1 : K) := by
  simp only [idealRealBasis, idealIntegerBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
  rw [fractionalIdealLatticeBasis_apply, basisOfFractionalIdeal_apply]
  have he := (idealFractionalEquiv K J).apply_symm_apply
    (fractionalIdealBasis K (FractionalIdeal.mk0 K J) (idealBasisIndex K J i))
  exact (congr_arg (fun x => mixedEmbedding K x.1) he).symm

/-- Real coordinates evaluated on an integer vector equal the genuine mixed embedding. -/
theorem idealRealCoordinates_intCast (x : Fin (finrank ℚ K) → ℤ) :
    idealRealCoordinates K J (fun i => (x i : ℝ)) = mixedEmbedding K (idealIntegerMap K J x : K) := by
  change (idealRealBasis K J).equivFun.symm (fun i => (x i : ℝ)) = _
  rw [Basis.equivFun_symm_apply]
  change _ = mixedEmbedding K (((idealIntegerBasis K J).equivFun.symm x).1 : K)
  rw [Basis.equivFun_symm_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [idealRealBasis_eq_mixedEmbedding, Int.cast_smul_eq_zsmul]
  change _ = mixedEmbedding K ((algebraMap (𝓞 K) K) ((x i : ℤ) • (idealIntegerBasis K J i).1))
  rw [map_zsmul, map_zsmul]

end LambertDigits.NumberFields.Binary.TwistedIdeals
