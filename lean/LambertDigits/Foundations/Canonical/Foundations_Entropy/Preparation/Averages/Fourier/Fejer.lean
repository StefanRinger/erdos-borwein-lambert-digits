import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Basic
import Mathlib.Data.ZMod.ValMinAbs

/-! # The discrete Fejér dither

The nonnegative grid weights are the squared modulus of a finite geometric sum,
divided by `F M`. Character orthogonality gives their Fourier coefficients by counting
pairs of indices. Thus normalization and the triangular spectrum are finite identities
(Lemma and the discrete repair of Proposition).
-/

open Finset Complex
open scoped ComplexConjugate

namespace LambertDigits.Averages

variable {M : ℕ} [NeZero M]

/-- The length-`F` geometric sum evaluated on the dither grid.
-/
noncomputable def dirichletGrid (F : ℕ) (k : ZMod M) : ℂ :=
  ∑ j : Fin F, ZMod.stdAddChar (((j : ℕ) : ZMod M) * k)

/-- Nonnegative Fejér weights on the `M`-grid.
-/
noncomputable def fejerWeight (F : ℕ) (k : ZMod M) : ℝ :=
  Complex.normSq (dirichletGrid F k) / ((F : ℝ) * M)

/-- Fejér weights are nonnegative.
-/
theorem fejerWeight_nonneg (F : ℕ) (k : ZMod M) : 0 ≤ fejerWeight F k :=
  div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The geometric sum has norm at most its number of terms.
-/
theorem norm_dirichletGrid_le (F : ℕ) (k : ZMod M) : ‖dirichletGrid F k‖ ≤ F := by
  calc ‖dirichletGrid F k‖ ≤ ∑ j : Fin F, ‖ZMod.stdAddChar (((j : ℕ) : ZMod M) * k)‖ :=
        norm_sum_le _ _
    _ = F := by simp only [norm_gridChar, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]

/-- Expanding the squared geometric sum gives a finite double character sum.
-/
theorem normSq_dirichletGrid_eq_sum (F : ℕ) (k : ZMod M) :
    (Complex.normSq (dirichletGrid F k) : ℂ) =
      ∑ i : Fin F, ∑ j : Fin F, ZMod.stdAddChar (((i : ℕ) - (j : ℕ) : ZMod M) * k) := by
  rw [← Complex.mul_conj, dirichletGrid, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conj_gridChar, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The unnormalized Fejér spectrum counts index differences, with no analytic limits.
-/
theorem gridFourier_normSq_dirichletGrid (F : ℕ) (a : ZMod M) :
    gridFourier (fun k => (Complex.normSq (dirichletGrid F k) : ℂ)) a =
      ∑ i : Fin F, ∑ j : Fin F,
        if a + ((i : ℕ) : ZMod M) - ((j : ℕ) : ZMod M) = 0 then (M : ℂ) else 0 := by
  simp only [gridFourier, normSq_dirichletGrid_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hchar : ∀ k : ZMod M, ZMod.stdAddChar (a * k) *
      ZMod.stdAddChar (((i : ℕ) - (j : ℕ) : ZMod M) * k) =
        ZMod.stdAddChar ((a + ((i : ℕ) : ZMod M) - ((j : ℕ) : ZMod M)) * k) := by
    intro k
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [hchar, sum_gridChar]

/-- The Fourier coefficient of normalized Fejér weights is the number of index pairs
with the prescribed difference, divided by `F`.
-/
theorem gridFourier_fejerWeight (F : ℕ) (a : ZMod M) :
    gridFourier (fun k => (fejerWeight F k : ℂ)) a =
      (∑ i : Fin F, ∑ j : Fin F,
        if a + ((i : ℕ) : ZMod M) - ((j : ℕ) : ZMod M) = 0 then (1 : ℂ) else 0) / F := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc gridFourier (fun k => (fejerWeight F k : ℂ)) a
      = gridFourier (fun k => (Complex.normSq (dirichletGrid F k) : ℂ)) a /
          ((F : ℂ) * M) := by
        simp only [gridFourier, fejerWeight, ofReal_div, ofReal_mul, ofReal_natCast,
          mul_div_assoc, sum_div]
    _ = (∑ i : Fin F, ∑ j : Fin F,
          if a + ((i : ℕ) : ZMod M) - ((j : ℕ) : ZMod M) = 0 then (1 : ℂ) else 0) / F := by
        rw [gridFourier_normSq_dirichletGrid]
        have hsum : (∑ i : Fin F, ∑ j : Fin F,
            if a + ((i : ℕ) : ZMod M) - ((j : ℕ) : ZMod M) = 0 then (M : ℂ) else 0) =
            (∑ i : Fin F, ∑ j : Fin F,
              if a + ((i : ℕ) : ZMod M) - ((j : ℕ) : ZMod M) = 0 then (1 : ℂ) else 0) * M := by
          simp only [sum_mul, ite_mul, one_mul, zero_mul]
        rw [hsum]
        exact mul_div_mul_right _ _ hM

omit [NeZero M] in
/-- Casting indices of `Fin F` into `ZMod M` is injective when `F ≤ M`.
-/
theorem fin_natCast_eq_iff {F : ℕ} (hFM : F ≤ M) (i j : Fin F) :
    ((i : ℕ) : ZMod M) = (j : ℕ) ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (i.isLt.trans_le hFM),
    Nat.mod_eq_of_lt (j.isLt.trans_le hFM), Fin.val_inj]

/-- The Fejér grid weights have total mass one whenever `0 < F ≤ M`.
-/
theorem sum_fejerWeight {F : ℕ} (hF : 0 < F) (hFM : F ≤ M) :
    ∑ k : ZMod M, fejerWeight F k = 1 := by
  have hFc : (F : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  have h := gridFourier_fejerWeight (M := M) F 0
  simp only [gridFourier_zero, zero_add, sub_eq_zero, fin_natCast_eq_iff hFM,
    Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self hFc] at h
  exact_mod_cast h

/-- The Fejér dither as a finite probability sample.
-/
noncomputable def fejerSample {F : ℕ} (hF : 0 < F) (hFM : F ≤ M) : Sample (ZMod M) where
  s := univ
  w := fejerWeight F
  w_nonneg := fun k _ => fejerWeight_nonneg F k
  sum_w := sum_fejerWeight hF hFM

/-- The Fejér kernel is at most `F`, so each grid weight is at most `F/M`.
-/
theorem fejerWeight_le {F : ℕ} (hF : 0 < F) (k : ZMod M) :
    fejerWeight F k ≤ (F : ℝ) / M := by
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hnorm := norm_dirichletGrid_le F k
  have hsq : Complex.normSq (dirichletGrid F k) ≤ (F : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (dirichletGrid F k)]
  calc fejerWeight F k ≤ (F : ℝ) ^ 2 / ((F : ℝ) * M) :=
        div_le_div_of_nonneg_right hsq (mul_pos hFr hMr).le
    _ = (F : ℝ) / M := by field_simp

end LambertDigits.Averages
