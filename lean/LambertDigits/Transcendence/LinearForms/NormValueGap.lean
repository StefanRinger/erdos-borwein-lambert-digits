import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General algebraic value gap with denominator transfer

This component uses only the existing number-field norm and
`NumberField.norm_norm_le_norm_mul_house_pow`. The values may come
from any fixed number field; no linear form in logarithms occurs.

The statement does not yet replace `algebraicValueGap`: there,
the concrete jets must first be represented as elements of a fixed
number field, their denominators cleared, and their houses bounded uniformly.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

variable {K : Type*} [Field K] [NumberField K]

/-- The rational norm of a nonzero algebraic integer has absolute
value at least one. -/
theorem integral_norm_one_le {α : K} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ α‖ := by
  have hint : IsIntegral ℤ (Algebra.norm ℚ α) := Algebra.isIntegral_norm ℚ hα
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hzeq : (z : ℚ) = Algebra.norm ℚ α := by simpa using hz
  have hz0 : z ≠ 0 := by
    intro h
    have hn : Algebra.norm ℚ α = 0 := by simpa [h] using hzeq.symm
    exact hα0 (Algebra.norm_eq_zero_iff.mp hn)
  rw [← hzeq, Int.norm_cast_rat, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hz0

/-- The existing upper norm estimate gives the algebraic lower
bound at each individual complex embedding. -/
theorem embedding_mul_house_pow_ge_one (σ : K →+* ℂ) {α : K}
    (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) :
    1 ≤ ‖σ α‖ * NumberField.house α ^ (Module.finrank ℚ K - 1) :=
  (integral_norm_one_le hα hα0).trans
    (NumberField.norm_norm_le_norm_mul_house_pow α σ)

/-- Any upper bound on the house may replace the house itself. -/
theorem embedding_mul_pow_ge_one (σ : K →+* ℂ) {α : K} {H : ℝ}
    (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) (hH : NumberField.house α ≤ H) :
    1 ≤ ‖σ α‖ * H ^ (Module.finrank ℚ K - 1) := by
  apply (embedding_mul_house_pow_ge_one σ hα hα0).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (NumberField.house_nonneg α) hH _) (norm_nonneg _)

/-- Reciprocal form of the algebraic value gap. -/
theorem embedding_lower_bound (σ : K →+* ℂ) {α : K} {H : ℝ}
    (hα : IsIntegral ℤ α) (hα0 : α ≠ 0) (hH0 : 0 < H)
    (hH : NumberField.house α ≤ H) :
    1 / H ^ (Module.finrank ℚ K - 1) ≤ ‖σ α‖ :=
  (div_le_iff₀ (pow_pos hH0 _)).mpr (embedding_mul_pow_ge_one σ hα hα0 hH)

/-- After multiplication by a positive integer denominator D,
the denominator loss is exactly D to the degree of the field. -/
theorem denominator_embedding_mul_pow_ge_one (σ : K →+* ℂ)
    {t : K} {D : ℕ} {M : ℝ} (hD : 1 ≤ D) (ht : t ≠ 0)
    (hint : IsIntegral ℤ ((D : K) * t))
    (hhouse : NumberField.house ((D : K) * t) ≤ (D : ℝ) * M) :
    1 ≤ ‖σ t‖ * ((D : ℝ) ^ Module.finrank ℚ K *
      M ^ (Module.finrank ℚ K - 1)) := by
  have hD0 : (D : K) ≠ 0 := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mp hD)
  have hscaled := embedding_mul_pow_ge_one σ hint (mul_ne_zero hD0 ht) hhouse
  simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hscaled
  have hd : 1 ≤ Module.finrank ℚ K := Nat.succ_le_iff.mpr Module.finrank_pos
  have hpow :
      (D : ℝ) ^ (Module.finrank ℚ K - 1) * D =
        (D : ℝ) ^ Module.finrank ℚ K := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  calc
    1 ≤ ((D : ℝ) * ‖σ t‖) * ((D : ℝ) * M) ^ (Module.finrank ℚ K - 1) :=
      hscaled
    _ = ‖σ t‖ *
        (((D : ℝ) ^ (Module.finrank ℚ K - 1) * D) *
          M ^ (Module.finrank ℚ K - 1)) := by
      rw [mul_pow]
      ring
    _ = ‖σ t‖ * ((D : ℝ) ^ Module.finrank ℚ K *
        M ^ (Module.finrank ℚ K - 1)) := by rw [hpow]

/-- Explicit reciprocal lower bound after clearing denominators;
all powers have natural-number exponents and the denominator is strictly positive. -/
theorem denominator_embedding_lower_bound (σ : K →+* ℂ)
    {t : K} {D : ℕ} {M : ℝ} (hD : 1 ≤ D) (hM : 0 < M) (ht : t ≠ 0)
    (hint : IsIntegral ℤ ((D : K) * t))
    (hhouse : NumberField.house ((D : K) * t) ≤ (D : ℝ) * M) :
    1 / ((D : ℝ) ^ Module.finrank ℚ K * M ^ (Module.finrank ℚ K - 1)) ≤
      ‖σ t‖ := by
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast (Nat.succ_le_iff.mp hD : 0 < D)
  apply (div_le_iff₀ (mul_pos (pow_pos hDpos _) (pow_pos hM _))).mpr
  exact denominator_embedding_mul_pow_ge_one σ hD ht hint hhouse

/-- The zero-or-lower-bound form for later concrete algebraic jets. -/
theorem denominator_embedding_zero_or_lower_bound (σ : K →+* ℂ)
    {t : K} {D : ℕ} {M : ℝ} (hD : 1 ≤ D) (hM : 0 < M)
    (hint : IsIntegral ℤ ((D : K) * t))
    (hhouse : NumberField.house ((D : K) * t) ≤ (D : ℝ) * M) :
    t = 0 ∨
      1 / ((D : ℝ) ^ Module.finrank ℚ K * M ^ (Module.finrank ℚ K - 1)) ≤
        ‖σ t‖ := by
  by_cases ht : t = 0
  · exact Or.inl ht
  · exact Or.inr (denominator_embedding_lower_bound σ hD hM ht hint hhouse)

/-- Special case for a real number field, in the absolute-value
form needed for the real Feldman jets. -/
theorem real_denominator_abs_lower_bound (F : Subfield ℝ) [NumberField F]
    {t : F} {D : ℕ} {M : ℝ} (hD : 1 ≤ D) (hM : 0 < M) (ht : t ≠ 0)
    (hint : IsIntegral ℤ ((D : F) * t))
    (hhouse : NumberField.house ((D : F) * t) ≤ (D : ℝ) * M) :
    1 / ((D : ℝ) ^ Module.finrank ℚ F * M ^ (Module.finrank ℚ F - 1)) ≤
      |(t : ℝ)| := by
  let σ : F →+* ℂ := Complex.ofRealHom.comp F.subtype
  have h := denominator_embedding_lower_bound σ hD hM ht hint hhouse
  change 1 / ((D : ℝ) ^ Module.finrank ℚ F * M ^ (Module.finrank ℚ F - 1)) ≤
    ‖((t : ℝ) : ℂ)‖ at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.integral_norm_one_le
#print axioms LambertDigits.Transcendence.LinearForms.embedding_mul_house_pow_ge_one
#print axioms LambertDigits.Transcendence.LinearForms.embedding_mul_pow_ge_one
#print axioms LambertDigits.Transcendence.LinearForms.embedding_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.denominator_embedding_mul_pow_ge_one
#print axioms LambertDigits.Transcendence.LinearForms.denominator_embedding_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.denominator_embedding_zero_or_lower_bound
#print axioms LambertDigits.Transcendence.LinearForms.real_denominator_abs_lower_bound
