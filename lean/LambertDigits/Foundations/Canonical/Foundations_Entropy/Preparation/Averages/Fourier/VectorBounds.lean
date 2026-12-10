import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Vector
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.FejerSpectrum
import Mathlib.Data.Int.Interval

/-! # Probability bounds from finitely many Fourier coefficients

Fourier inversion bounds the deviation of a grid atom from the uniform mass by the
sum of nonzero coefficient norms. The centered Fejér frequency box has cardinality
at most `(2F)^T`, independently of the grid modulus.
-/

open Finset Complex

namespace LambertDigits.Averages

variable {M T : ℕ} [NeZero M]

/-- Frequencies retained by the Fejér dither.
-/
def gridFrequencySet (F : ℕ) : Finset (ZMod M) :=
  univ.filter fun a => a.valMinAbs.natAbs < F

/-- The one-dimensional Fejér frequency set has at most `2F` members.
-/
theorem card_gridFrequencySet_le (F : ℕ) : (gridFrequencySet (M := M) F).card ≤ 2 * F := by
  have hmap : ∀ a ∈ gridFrequencySet (M := M) F,
      a.valMinAbs ∈ Ico (-(F : ℤ)) F := by
    intro a ha
    have hn := (mem_filter.mp ha).2
    have hi : |a.valMinAbs| < (F : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Nat.cast_lt.mpr hn
    exact mem_Ico.mpr ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩
  calc (gridFrequencySet (M := M) F).card ≤ (Ico (-(F : ℤ)) F).card :=
        card_le_card_of_injOn _ hmap ZMod.injective_valMinAbs.injOn
    _ = 2 * F := by rw [Int.card_Ico]; omega

/-- The product Fejér frequency box.
-/
def gridFrequencyBox (F T : ℕ) : Finset (Fin T → ZMod M) :=
  Fintype.piFinset fun _ => gridFrequencySet F

/-- The number of retained product frequencies is at most `(2F)^T`.
-/
theorem card_gridFrequencyBox_le (F T : ℕ) :
    (gridFrequencyBox (M := M) F T).card ≤ (2 * F) ^ T := by
  rw [gridFrequencyBox, Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (card_gridFrequencySet_le F) T

/-- Membership in the frequency box is the coordinatewise centered bound.
-/
theorem mem_gridFrequencyBox_iff (F : ℕ) (a : Fin T → ZMod M) :
    a ∈ gridFrequencyBox F T ↔ ∀ j, (a j).valMinAbs.natAbs < F := by
  simp only [gridFrequencyBox, Fintype.mem_piFinset, gridFrequencySet, mem_filter, mem_univ,
    true_and]

namespace Sample

variable {ι : Type*} (S : LambertDigits.Averages.Sample ι)

/-- The nonzero Fourier coefficients bound each atom's deviation from uniformity.
-/
theorem abs_law_sub_uniform_le_gridVectorFourier (X : ι → Fin T → ZMod M)
    (x : Fin T → ZMod M) :
    |S.law X x - 1 / (M : ℝ) ^ T| ≤
      (∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0, ‖S.gridVectorCharMean X a‖) /
        (M : ℝ) ^ T := by
  have hsum : ‖∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0,
      gridVectorChar (-a) x * S.gridVectorCharMean X a‖ ≤
      ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0, ‖S.gridVectorCharMean X a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_gridVectorChar, one_mul]
  calc |S.law X x - 1 / (M : ℝ) ^ T|
      = ‖((S.law X x - 1 / (M : ℝ) ^ T : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(S.law X x : ℂ) - 1 / (M : ℂ) ^ T‖ := by congr 1; push_cast; rfl
    _ = ‖((M : ℂ) ^ T)⁻¹ * ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0,
        gridVectorChar (-a) x * S.gridVectorCharMean X a‖ := by
          rw [S.law_sub_uniform_eq_gridVectorFourier]
    _ ≤ ((M : ℝ) ^ T)⁻¹ *
        ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0, ‖S.gridVectorCharMean X a‖ := by
          rw [norm_mul, norm_inv, norm_pow, RCLike.norm_natCast]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- A bound on the total nontrivial Fourier mass gives an atom bound.
-/
theorem law_le_of_sum_gridVectorCharMean_le (X : ι → Fin T → ZMod M) {δ : ℝ}
    (hδ : ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0, ‖S.gridVectorCharMean X a‖ ≤ δ)
    (x : Fin T → ZMod M) : S.law X x ≤ (1 + δ) / (M : ℝ) ^ T := by
  have h := (le_abs_self (S.law X x - 1 / (M : ℝ) ^ T)).trans
    (S.abs_law_sub_uniform_le_gridVectorFourier X x)
  have h' := div_le_div_of_nonneg_right hδ (pow_nonneg (Nat.cast_nonneg M) T)
  calc S.law X x = 1 / (M : ℝ) ^ T + (S.law X x - 1 / (M : ℝ) ^ T) := by ring
    _ ≤ 1 / (M : ℝ) ^ T + δ / (M : ℝ) ^ T := add_le_add le_rfl (h.trans h')
    _ = (1 + δ) / (M : ℝ) ^ T := by ring

/-- If at most `(2F)^T` nonzero coefficients survive and each is at most
`3/(8(2F)^T)`, every grid atom has mass at most `11/(8M^T)`.
-/
theorem law_le_eleven_eighths_of_gridFourier (X : ι → Fin T → ZMod M) {F : ℕ}
    (hF : 0 < F)
    (hzero : ∀ a, a ∉ gridFrequencyBox F T → S.gridVectorCharMean X a = 0)
    (hsmall : ∀ a ∈ gridFrequencyBox F T, a ≠ 0 →
      ‖S.gridVectorCharMean X a‖ ≤ 3 / (8 * ((2 * F : ℕ) : ℝ) ^ T))
    (x : Fin T → ZMod M) : S.law X x ≤ (11 / 8 : ℝ) / (M : ℝ) ^ T := by
  have hC : (0 : ℝ) < ((2 * F : ℕ) : ℝ) ^ T := by positivity
  have heq : ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0, ‖S.gridVectorCharMean X a‖ =
      ∑ a ∈ (gridFrequencyBox (M := M) F T).erase 0, ‖S.gridVectorCharMean X a‖ := by
    symm
    refine sum_subset (erase_subset_erase _ (subset_univ _)) fun a ha hnot => ?_
    have ha0 := (mem_erase.mp ha).1
    have hbox : a ∉ gridFrequencyBox F T := by
      intro h
      exact hnot (mem_erase.mpr ⟨ha0, h⟩)
    rw [hzero a hbox, norm_zero]
  have hsum : ∑ a ∈ (univ : Finset (Fin T → ZMod M)).erase 0, ‖S.gridVectorCharMean X a‖ ≤
      3 / 8 := by
    rw [heq]
    calc ∑ a ∈ (gridFrequencyBox (M := M) F T).erase 0, ‖S.gridVectorCharMean X a‖
        ≤ ∑ _a ∈ (gridFrequencyBox (M := M) F T).erase 0,
            3 / (8 * ((2 * F : ℕ) : ℝ) ^ T) :=
          sum_le_sum fun a ha => hsmall a (mem_erase.mp ha).2 (mem_erase.mp ha).1
      _ = (((gridFrequencyBox (M := M) F T).erase 0).card : ℝ) *
          (3 / (8 * ((2 * F : ℕ) : ℝ) ^ T)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (((2 * F : ℕ) : ℝ) ^ T) * (3 / (8 * ((2 * F : ℕ) : ℝ) ^ T)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (card_erase_le.trans (card_gridFrequencyBox_le (M := M) F T))
      _ = 3 / 8 := by field_simp
  have h := S.law_le_of_sum_gridVectorCharMean_le X hsum x
  norm_num at h ⊢
  exact h

end Sample

end LambertDigits.Averages
