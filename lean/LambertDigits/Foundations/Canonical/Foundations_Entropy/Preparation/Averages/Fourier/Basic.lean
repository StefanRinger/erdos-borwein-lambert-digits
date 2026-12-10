import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier analysis on the finite dither grid

The positive-exponent transform used in Lemma and Proposition is a sign change
of Mathlib's `ZMod.dft`. All sums run over `ZMod M`; no limiting Fourier expansion is
used for the real small-prime phase.
-/

open Finset Complex
open scoped ComplexConjugate

namespace LambertDigits.Averages

variable {M : ℕ} [NeZero M]

/-- Character orthogonality on the dither grid.
-/
theorem sum_gridChar (a : ZMod M) :
    ∑ k : ZMod M, ZMod.stdAddChar (a * k) = if a = 0 then (M : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

/-- Positive-exponent Fourier transform of grid weights. Probability
weights are transformed without an additional normalization factor.
-/
noncomputable def gridFourier (f : ZMod M → ℂ) (a : ZMod M) : ℂ :=
  ∑ k : ZMod M, ZMod.stdAddChar (a * k) * f k

/-- Our sign convention is Mathlib's discrete Fourier transform at `-a`.
-/
theorem gridFourier_eq_dft_neg (f : ZMod M → ℂ) (a : ZMod M) :
    gridFourier f a = ZMod.dft f (-a) := by
  simp only [gridFourier, ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul, mul_comm]

/-- The zero Fourier coefficient is total mass.
-/
theorem gridFourier_zero (f : ZMod M → ℂ) : gridFourier f 0 = ∑ k, f k := by
  simp only [gridFourier, zero_mul, AddChar.map_zero_eq_one, one_mul]

/-- Finite Fourier inversion on the dither grid.
-/
theorem gridFourier_inversion (f : ZMod M → ℂ) (x : ZMod M) :
    f x = (M : ℂ)⁻¹ * ∑ a : ZMod M, ZMod.stdAddChar (-(a * x)) * gridFourier f a := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply, smul_eq_mul] at h
  rw [← h]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun a => ?_
  simp only [Equiv.neg_apply, neg_mul, neg_neg, gridFourier_eq_dft_neg, smul_eq_mul]

/-- Every standard grid character has unit norm.
-/
theorem norm_gridChar (a : ZMod M) : ‖ZMod.stdAddChar a‖ = 1 := by
  exact (ZMod.toCircle a).norm_coe

/-- Complex conjugation negates a grid character's argument.
-/
theorem conj_gridChar (a : ZMod M) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv]
  exact (AddChar.inv_apply_eq_conj _ _).symm

namespace Sample

variable {ι κ : Type*} (S : LambertDigits.Averages.Sample ι)

/-- Fourier coefficient of a grid-valued observable on a finite sample.
-/
noncomputable def gridCharMean (X : ι → ZMod M) (a : ZMod M) : ℂ :=
  ∑ i ∈ S.s, (S.w i : ℂ) * ZMod.stdAddChar (a * X i)

/-- The constant character has expectation one.
-/
theorem gridCharMean_zero (X : ι → ZMod M) : S.gridCharMean X 0 = 1 := by
  simp only [gridCharMean, zero_mul, AddChar.map_zero_eq_one, mul_one, ← ofReal_sum,
    S.sum_w, ofReal_one]

/-- Every Fourier coefficient of a probability sample has norm at most one.
-/
theorem norm_gridCharMean_le_one (X : ι → ZMod M) (a : ZMod M) :
    ‖S.gridCharMean X a‖ ≤ 1 := by
  calc ‖S.gridCharMean X a‖
      ≤ ∑ i ∈ S.s, ‖(S.w i : ℂ) * ZMod.stdAddChar (a * X i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ S.s, S.w i := by
      refine sum_congr rfl fun i hi => ?_
      rw [norm_mul, norm_gridChar, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (S.w_nonneg i hi)]
    _ = 1 := S.sum_w

/-- Independent product of two finite samples (Lemma and Proposition).
-/
noncomputable def prod (T : LambertDigits.Averages.Sample κ) : LambertDigits.Averages.Sample (ι × κ) where
  s := S.s ×ˢ T.s
  w := fun p => S.w p.1 * T.w p.2
  w_nonneg := fun p hp => mul_nonneg (S.w_nonneg p.1 (mem_product.mp hp).1)
    (T.w_nonneg p.2 (mem_product.mp hp).2)
  sum_w := by
    rw [sum_product]
    simp only [← mul_sum, T.sum_w, mul_one, S.sum_w]

/-- Independent addition multiplies Fourier coefficients.
-/
theorem gridCharMean_prod_add (T : LambertDigits.Averages.Sample κ)
    (X : ι → ZMod M) (Y : κ → ZMod M) (a : ZMod M) :
    (S.prod T).gridCharMean (fun p => X p.1 + Y p.2) a =
      S.gridCharMean X a * T.gridCharMean Y a := by
  simp only [gridCharMean, prod, sum_product, ofReal_mul, mul_add,
    AddChar.map_add_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

end Sample

end LambertDigits.Averages
