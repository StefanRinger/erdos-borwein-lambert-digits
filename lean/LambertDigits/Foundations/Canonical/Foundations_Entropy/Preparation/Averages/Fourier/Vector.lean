import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Basic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.FiniteModel

/-! # Fourier inversion on finite product grids

Coordinatewise characters identify the dual of `(ZMod M)^T` with the same finite
product. Orthogonality and inversion are proved by finite products of the one-dimensional
identities. Probability bounds use the existing finite `Sample` expectations.
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M T : ℕ} [NeZero M]

/-- Product character on the finite dither grid.
-/
noncomputable def gridVectorChar (a x : Fin T → ZMod M) : ℂ :=
  ∏ j : Fin T, ZMod.stdAddChar (a j * x j)

/-- The zero frequency is the constant character one.
-/
theorem gridVectorChar_zero (x : Fin T → ZMod M) : gridVectorChar 0 x = 1 := by
  simp only [gridVectorChar, Pi.zero_apply, zero_mul, AddChar.map_zero_eq_one, prod_const_one]

/-- The character pairing is symmetric.
-/
theorem gridVectorChar_comm (a x : Fin T → ZMod M) : gridVectorChar a x = gridVectorChar x a := by
  simp only [gridVectorChar, mul_comm]

/-- Product characters turn vector addition into multiplication.
-/
theorem gridVectorChar_add (a x y : Fin T → ZMod M) :
    gridVectorChar a (x + y) = gridVectorChar a x * gridVectorChar a y := by
  simp only [gridVectorChar, Pi.add_apply, mul_add, AddChar.map_add_eq_mul, prod_mul_distrib]

/-- Opposite frequencies reduce a pair of character factors to a difference.
-/
theorem gridVectorChar_neg_mul (a x y : Fin T → ZMod M) :
    gridVectorChar (-a) x * gridVectorChar a y = gridVectorChar a (y - x) := by
  rw [gridVectorChar, gridVectorChar, gridVectorChar, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Pi.neg_apply, Pi.sub_apply]
  ring

/-- Every product character has norm one.
-/
theorem norm_gridVectorChar (a x : Fin T → ZMod M) : ‖gridVectorChar a x‖ = 1 := by
  simp only [gridVectorChar, Complex.norm_prod, norm_gridChar, prod_const_one]

/-- Orthogonality of product-grid characters.
-/
theorem sum_gridVectorChar (a : Fin T → ZMod M) :
    ∑ x : Fin T → ZMod M, gridVectorChar a x = if a = 0 then (M : ℂ) ^ T else 0 := by
  unfold gridVectorChar
  rw [← Fintype.prod_sum (fun (j : Fin T) (k : ZMod M) => ZMod.stdAddChar (a j * k))]
  simp only [sum_gridChar]
  by_cases ha : a = 0
  · simp only [ha, Pi.zero_apply, if_true, prod_const, card_univ, Fintype.card_fin]
  · rw [if_neg ha]
    have hne : ∃ j, a j ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    obtain ⟨j, hj⟩ := hne
    exact prod_eq_zero (mem_univ j) (if_neg hj)

/-- Positive-exponent Fourier transform on a finite product grid.
-/
noncomputable def gridVectorFourier (f : (Fin T → ZMod M) → ℂ)
    (a : Fin T → ZMod M) : ℂ := ∑ x, gridVectorChar a x * f x

/-- Fourier inversion with the grid cardinality still multiplied through.
-/
theorem gridVectorFourier_inversion_mul (f : (Fin T → ZMod M) → ℂ)
    (x : Fin T → ZMod M) :
    ∑ a, gridVectorChar (-a) x * gridVectorFourier f a = (M : ℂ) ^ T * f x := by
  simp only [gridVectorFourier, mul_sum, ← mul_assoc, gridVectorChar_neg_mul]
  rw [sum_comm]
  have hsum (y : Fin T → ZMod M) : ∑ a, gridVectorChar a (y - x) =
      if y = x then (M : ℂ) ^ T else 0 := by
    simp_rw [gridVectorChar_comm _ (y - x)]
    simp only [sum_gridVectorChar, sub_eq_zero]
  simp only [← sum_mul, hsum, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- Finite Fourier inversion on the product grid.
-/
theorem gridVectorFourier_inversion (f : (Fin T → ZMod M) → ℂ)
    (x : Fin T → ZMod M) :
    f x = ((M : ℂ) ^ T)⁻¹ * ∑ a, gridVectorChar (-a) x * gridVectorFourier f a := by
  rw [gridVectorFourier_inversion_mul]
  have hM : (M : ℂ) ^ T ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne M)
  rw [← mul_assoc, inv_mul_cancel₀ hM, one_mul]

namespace Sample

variable {ι κ : Type*} (S : LambertDigits.Averages.Sample ι)

/-- Product-grid Fourier coefficient of a finite observable.
-/
noncomputable def gridVectorCharMean (X : ι → Fin T → ZMod M)
    (a : Fin T → ZMod M) : ℂ := S.complexMean (fun i => gridVectorChar a (X i))

/-- The product-grid zero frequency has expectation one.
-/
theorem gridVectorCharMean_zero (X : ι → Fin T → ZMod M) : S.gridVectorCharMean X 0 = 1 := by
  simp only [gridVectorCharMean, gridVectorChar_zero, S.complexMean_one]

/-- Product-grid Fourier coefficients have norm at most one.
-/
theorem norm_gridVectorCharMean_le_one (X : ι → Fin T → ZMod M) (a : Fin T → ZMod M) :
    ‖S.gridVectorCharMean X a‖ ≤ 1 := by
  exact (S.norm_complexMean_le _).trans (by
    simp only [norm_gridVectorChar, mul_one, S.sum_w, le_refl])

/-- Transforming a complete finite law is taking the corresponding character expectation.
-/
theorem gridVectorFourier_law (X : ι → Fin T → ZMod M) (a : Fin T → ZMod M) :
    gridVectorFourier (fun x => (S.law X x : ℂ)) a = S.gridVectorCharMean X a := by
  rw [gridVectorCharMean, S.complexMean_eq_sum_law, gridVectorFourier]
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- Independent vector addition multiplies product-grid Fourier coefficients.
-/
theorem gridVectorCharMean_prod_add (Q : LambertDigits.Averages.Sample κ)
    (X : ι → Fin T → ZMod M) (Y : κ → Fin T → ZMod M) (a : Fin T → ZMod M) :
    (S.prod Q).gridVectorCharMean (fun p => X p.1 + Y p.2) a =
      S.gridVectorCharMean X a * Q.gridVectorCharMean Y a := by
  simp only [gridVectorCharMean, complexMean, prod, sum_product, ofReal_mul,
    gridVectorChar_add, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-- Independent copies of a finite sample, one for each coordinate.
-/
noncomputable def power (T : ℕ) : LambertDigits.Averages.Sample (Fin T → ι) where
  s := Fintype.piFinset fun _ => S.s
  w := fun x => ∏ j : Fin T, S.w (x j)
  w_nonneg := fun x hx => prod_nonneg fun j _ =>
    S.w_nonneg _ (Fintype.mem_piFinset.mp hx j)
  sum_w := by
    rw [← prod_univ_sum]
    simp only [S.sum_w, prod_const_one]

/-- Independent coordinates factor the product-grid Fourier coefficient.
-/
theorem power_gridVectorCharMean (X : ι → ZMod M) (a : Fin T → ZMod M) :
    (S.power T).gridVectorCharMean (fun x j => X (x j)) a =
      ∏ j : Fin T, S.gridCharMean X (a j) := by
  simp only [gridVectorCharMean, complexMean, power, gridVectorChar, ofReal_prod,
    ← prod_mul_distrib, gridCharMean]
  exact (prod_univ_sum (fun _ : Fin T => S.s)
    (fun j k => (S.w k : ℂ) * ZMod.stdAddChar (a j * X k))).symm

/-- Fourier inversion isolates the uniform atom and all nonzero frequencies.
-/
theorem law_sub_uniform_eq_gridVectorFourier (X : ι → Fin T → ZMod M)
    (x : Fin T → ZMod M) :
    (S.law X x : ℂ) - 1 / (M : ℂ) ^ T = ((M : ℂ) ^ T)⁻¹ *
      ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0,
        gridVectorChar (-a) x * S.gridVectorCharMean X a := by
  have h := gridVectorFourier_inversion (fun y => (S.law X y : ℂ)) x
  simp_rw [S.gridVectorFourier_law X] at h
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin T → ZMod M))] at h
  simp only [neg_zero, gridVectorChar_zero, S.gridVectorCharMean_zero, mul_one] at h
  rw [h]
  ring

end Sample

end LambertDigits.Averages
