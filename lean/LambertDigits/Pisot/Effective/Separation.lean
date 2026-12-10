import LambertDigits.Pisot.Effective.RootField
import LambertDigits.Pisot.Effective.Norm

/-! # Root separation and the gap at the unit circle -/

open LambertDigits.Pisot.Geometry
open Polynomial IntermediateField
open scoped ComplexConjugate

namespace LambertDigits.Pisot.Rates.Effective

variable {β : ℝ} {z w : ℂ}

/-- Both differences lie in a compositum of degree at most the square of
the polynomial degree. The same upper bound works at every embedding. -/
private theorem pair_bounds (hβ : IsPisot β) (hz : aeval z (minpoly ℤ β) = 0)
    (hw : aeval w (minpoly ℤ β) = 0) :
    let n := minimalPolynomialCode β
    let u := 1 / (1 + (R n : ℝ) ^ 2) ^ D n
    (z ≠ w → u ≤ ‖z - w‖) ∧ (1 - z * w ≠ 0 → u ≤ ‖1 - z * w‖) := by
  let n := minimalPolynomialCode β
  let K : IntermediateField ℚ ℂ := ℚ⟮z⟯ ⊔ ℚ⟮w⟯
  let : FiniteDimensional ℚ ℚ⟮z⟯ :=
    adjoin.finiteDimensional (show IsIntegral ℚ z from (root_integral hβ hz).tower_top)
  let : FiniteDimensional ℚ ℚ⟮w⟯ :=
    adjoin.finiteDimensional (show IsIntegral ℚ w from (root_integral hβ hw).tower_top)
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hK : Module.finrank ℚ K ≤ D n := by
    rw [D, sq]
    exact (finrank_sup_le ℚ⟮z⟯ ℚ⟮w⟯).trans
      (Nat.mul_le_mul (root_degree_le hβ hz) (root_degree_le hβ hw))
  let a : K := ⟨z, (show ℚ⟮z⟯ ≤ K from le_sup_left) (mem_adjoin_simple_self ℚ z)⟩
  let b : K := ⟨w, (show ℚ⟮w⟯ ≤ K from le_sup_right) (mem_adjoin_simple_self ℚ w)⟩
  have ha : aeval (a : ℂ) (minpoly ℤ β) = 0 := hz
  have hb : aeval (b : ℂ) (minpoly ℤ β) = 0 := hw
  have hi : IsIntegral ℤ a := ⟨_, minpoly.monic hβ.2.1, subfield_root ha⟩
  have hj : IsIntegral ℤ b := ⟨_, minpoly.monic hβ.2.1, subfield_root hb⟩
  have hU : 1 ≤ 1 + (R n : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ (σ : K →+* ℂ) : ‖σ a‖ ≤ (R n : ℝ) := root_le hβ (embedded_root ha σ)
  have h₂ (σ : K →+* ℂ) : ‖σ b‖ ≤ (R n : ℝ) := root_le hβ (embedded_root hb σ)
  constructor
  · intro hne
    have hne' : a - b ≠ 0 := sub_ne_zero.mpr fun h => hne (congrArg Subtype.val h)
    apply norm_lower (hi.sub hj) hne' (algebraMap K ℂ) hK hU
    intro σ
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by nlinarith [h₁ σ, h₂ σ, sq_nonneg ((R n : ℝ) - 1)])
  · intro hne
    have hne' : 1 - a * b ≠ 0 := fun h => hne (congrArg (fun x : K => (x : ℂ)) h)
    apply norm_lower (isIntegral_one.sub (hi.mul hj)) hne' (algebraMap K ℂ) hK hU
    intro σ
    rw [map_sub, map_one, map_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_mul, sq]
    exact add_le_add_right (mul_le_mul (h₁ σ) (h₂ σ) (norm_nonneg _) (by positivity)) _

private theorem reciprocal_J (n : ℕ) :
    2 * (1 / (J n : ℝ)) = 1 / (1 + (R n : ℝ) ^ 2) ^ D n := by
  unfold J
  push_cast
  field_simp

theorem root_separation (hβ : IsPisot β) (hz : aeval z (minpoly ℤ β) = 0)
    (hw : aeval w (minpoly ℤ β) = 0) (hne : z ≠ w) :
    1 / (J (minimalPolynomialCode β) : ℝ) ≤ ‖z - w‖ := by
  have h := (pair_bounds hβ hz hw).1 hne
  rw [← reciprocal_J] at h
  linarith [norm_nonneg (z - w)]

theorem stable_gap (hβ : IsPisot β) (hz : aeval z (minpoly ℤ β) = 0)
    (hne : z ≠ (β : ℂ)) :
    1 / (J (minimalPolynomialCode β) : ℝ) ≤ 1 - ‖z‖ := by
  have hw : aeval (conj z) (minpoly ℤ β) = 0 := by
    change aeval ((conj : ℂ →+* ℂ).toIntAlgHom z) (minpoly ℤ β) = 0
    rw [aeval_algHom_apply, hz, map_zero]
  have hpos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg z) (hβ.2.2 z hz hne) (by decide))
  have he : ‖1 - z * conj z‖ = 1 - ‖z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have h := (pair_bounds hβ hz hw).2 (norm_pos_iff.mp (he.symm ▸ hpos))
  rw [he, ← reciprocal_J] at h
  linarith [sq_nonneg (1 - ‖z‖)]

end LambertDigits.Pisot.Rates.Effective
