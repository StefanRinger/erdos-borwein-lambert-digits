import LambertDigits.Applications.Classical.CyclotomicField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Gaussian integers as the actual ring of integers

The existing integral power basis of the fourth cyclotomic field gives
`GaussianInt ≃+* 𝓞 GaussianNumberField`. An explicit two-element basis
computes the algebraic norm as `m²+n²`.
-/

noncomputable section
open scoped BigOperators NumberField Matrix
open Module

namespace LambertDigits.Applications.Classical

/-- The integral primitive fourth root in the concrete Gaussian number field. -/
def gaussianZeta : 𝓞 GaussianNumberField :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianNumberField).toInteger

theorem gaussianZeta_isPrimitiveRoot : IsPrimitiveRoot gaussianZeta 4 :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ GaussianNumberField).toInteger_isPrimitiveRoot

theorem gaussianZeta_sq : gaussianZeta ^ 2 = -1 := by
  have hfour := gaussianZeta_isPrimitiveRoot.pow_eq_one
  have hsq : (gaussianZeta ^ 2) ^ 2 = 1 := by
    simpa only [← pow_mul] using hfour
  exact (sq_eq_one_iff.mp hsq).resolve_left
    (gaussianZeta_isPrimitiveRoot.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem gaussianZeta_adjoin : Algebra.adjoin ℤ ({gaussianZeta} : Set (𝓞 GaussianNumberField)) = ⊤ := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ GaussianNumberField) (2 ^ 2) :=
    IsCyclotomicExtension.zeta_spec 4 ℚ GaussianNumberField
  simpa only [IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen, gaussianZeta] using
    hζ.integralPowerBasisOfPrimePow.adjoin_gen_eq_top

/-- The literal evaluation `m+ni ↦ m+nζ`. -/
def gaussianIntegerHom : GaussianInt →+* 𝓞 GaussianNumberField :=
  Zsqrtd.lift ⟨gaussianZeta, by simpa only [pow_two, Int.cast_neg, Int.cast_one] using gaussianZeta_sq⟩

theorem gaussianIntegerHom_injective : Function.Injective gaussianIntegerHom := by
  apply Zsqrtd.lift_injective
  intro n h
  have := mul_self_nonneg n
  omega

theorem gaussianIntegerHom_surjective : Function.Surjective gaussianIntegerHom := by
  apply (AlgHom.range_eq_top gaussianIntegerHom.toIntAlgHom).mp
  apply top_le_iff.mp
  rw [← gaussianZeta_adjoin]
  apply Algebra.adjoin_le
  intro x hx
  obtain rfl : x = gaussianZeta := Set.mem_singleton_iff.mp hx
  exact ⟨Zsqrtd.sqrtd, by simp [gaussianIntegerHom, Zsqrtd.lift]⟩

/-- The actual ring of integers of `ℚ(i)` is the Gaussian integer ring. -/
def gaussianIntegersEquiv : GaussianInt ≃+* 𝓞 GaussianNumberField :=
  RingEquiv.ofBijective gaussianIntegerHom
    ⟨gaussianIntegerHom_injective, gaussianIntegerHom_surjective⟩

/-- The two integer coordinates, as a linear equivalence. -/
def gaussianCoordinates : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.re, x.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv x := by cases x; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [zsmul_eq_mul, Zsqrtd.re_smul, Zsqrtd.im_smul]

/-- The ordinary basis `1,i` of the Gaussian integers over `ℤ`. -/
def gaussianIntegerBasis : Basis (Fin 2) ℤ GaussianInt :=
  Basis.ofEquivFun gaussianCoordinates

theorem gaussianInteger_algebraNorm (x : GaussianInt) :
    Algebra.norm ℤ x = x.re ^ 2 + x.im ^ 2 := by
  rw [Algebra.norm_eq_matrix_det gaussianIntegerBasis]
  have hmatrix : Algebra.leftMulMatrix gaussianIntegerBasis x =
      !![x.re, -x.im; x.im, x.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul, gaussianIntegerBasis,
        gaussianCoordinates, Basis.coe_ofEquivFun, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [hmatrix, Matrix.det_fin_two]
  simp [pow_two]

theorem gaussianInteger_absNorm_principal (x : GaussianInt) :
    Ideal.absNorm (Ideal.span ({gaussianIntegersEquiv x} : Set (𝓞 GaussianNumberField))) =
      x.re.natAbs ^ 2 + x.im.natAbs ^ 2 := by
  have hn := Algebra.norm_eq_of_algEquiv gaussianIntegersEquiv.toIntAlgEquiv x
  change Algebra.norm ℤ (gaussianIntegersEquiv x) = Algebra.norm ℤ x at hn
  rw [Ideal.absNorm_span_singleton, hn, gaussianInteger_algebraNorm]
  have h : x.re ^ 2 + x.im ^ 2 = Zsqrtd.norm x := by
    simp [Zsqrtd.norm]
    ring
  rw [h, GaussianInt.natAbs_norm_eq]
  simp only [pow_two]

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.gaussianIntegersEquiv
#print axioms LambertDigits.Applications.Classical.gaussianInteger_algebraNorm
#print axioms LambertDigits.Applications.Classical.gaussianInteger_absNorm_principal
