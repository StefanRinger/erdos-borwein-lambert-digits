import LambertDigits.Applications.Classical.GaussIntegers
import Mathlib.Algebra.Group.Units.Equiv

/-! # The four actual Gaussian units -/

noncomputable section
open scoped NumberField Matrix
namespace LambertDigits.Applications.Classical

def gaussianIUnit : GaussianIntˣ where
  val := Zsqrtd.sqrtd
  inv := -Zsqrtd.sqrtd
  val_inv := by ext <;> norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul]
  inv_val := by ext <;> norm_num [Zsqrtd.re_mul, Zsqrtd.im_mul]

def gaussianUnitEnumeration : Fin 4 → GaussianIntˣ :=
  ![1, -1, gaussianIUnit, -gaussianIUnit]

theorem gaussianUnitEnumeration_injective : Function.Injective gaussianUnitEnumeration := by
  intro i j h
  have hv := congrArg (fun u : GaussianIntˣ => (u : GaussianInt)) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [gaussianUnitEnumeration, gaussianIUnit, Zsqrtd.ext_iff] at hv

theorem gaussianUnitEnumeration_surjective : Function.Surjective gaussianUnitEnumeration := by
  intro u
  have hn := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have hnorm : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simpa [Zsqrtd.norm, pow_two] using hn
  have hrlo : -1 ≤ (u : GaussianInt).re := by
    nlinarith [sq_nonneg (u : GaussianInt).im, sq_nonneg ((u : GaussianInt).re + 1)]
  have hrhi : (u : GaussianInt).re ≤ 1 := by
    nlinarith [sq_nonneg (u : GaussianInt).im, sq_nonneg ((u : GaussianInt).re - 1)]
  have hilo : -1 ≤ (u : GaussianInt).im := by
    nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg ((u : GaussianInt).im + 1)]
  have hihi : (u : GaussianInt).im ≤ 1 := by
    nlinarith [sq_nonneg (u : GaussianInt).re, sq_nonneg ((u : GaussianInt).im - 1)]
  interval_cases hr : (u : GaussianInt).re <;>
    interval_cases hi : (u : GaussianInt).im <;>
      norm_num [hr, hi] at hnorm
  · refine ⟨1, ?_⟩
    apply Units.ext
    apply Zsqrtd.ext <;> simp [gaussianUnitEnumeration, gaussianIUnit, hr, hi]
  · refine ⟨3, ?_⟩
    apply Units.ext
    apply Zsqrtd.ext <;> simp [gaussianUnitEnumeration, gaussianIUnit, hr, hi]
  · refine ⟨2, ?_⟩
    apply Units.ext
    apply Zsqrtd.ext <;> simp [gaussianUnitEnumeration, gaussianIUnit, hr, hi]
  · refine ⟨0, ?_⟩
    apply Units.ext
    apply Zsqrtd.ext <;> simp [gaussianUnitEnumeration, gaussianIUnit, hr, hi]

/-- An explicit enumeration of all four units, with no classification assumption. -/
def gaussianUnitsEquivFin : GaussianIntˣ ≃ Fin 4 :=
  (Equiv.ofBijective gaussianUnitEnumeration
    ⟨gaussianUnitEnumeration_injective, gaussianUnitEnumeration_surjective⟩).symm

instance gaussianUnitsFintype : Fintype GaussianIntˣ :=
  Fintype.ofEquiv (Fin 4) gaussianUnitsEquivFin.symm

theorem gaussianUnits_card : Fintype.card GaussianIntˣ = 4 := by
  exact (Fintype.card_congr gaussianUnitsEquivFin).trans (Fintype.card_fin 4)

/-- The units of the actual ring of integers have the same four-element enumeration. -/
def gaussianIntegerRingUnitsEquivFin : (𝓞 GaussianNumberField)ˣ ≃ Fin 4 :=
  (Units.mapEquiv gaussianIntegersEquiv.toMulEquiv).toEquiv.symm.trans gaussianUnitsEquivFin

instance gaussianIntegerRingUnitsFintype : Fintype (𝓞 GaussianNumberField)ˣ :=
  Fintype.ofEquiv (Fin 4) gaussianIntegerRingUnitsEquivFin.symm

theorem gaussianIntegerRingUnits_card : Fintype.card (𝓞 GaussianNumberField)ˣ = 4 := by
  exact (Fintype.card_congr gaussianIntegerRingUnitsEquivFin).trans (Fintype.card_fin 4)

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.gaussianUnitsEquivFin
#print axioms LambertDigits.Applications.Classical.gaussianIntegerRingUnits_card
