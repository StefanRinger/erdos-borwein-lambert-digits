import LambertDigits.Pisot.Effective.GridComplex
import LambertDigits.Pisot.Rates.ConjugateExtraction

/-! # Exact interpretation of the integer Horner test -/

open LambertDigits.Pisot.Geometry
namespace LambertDigits.Pisot.Rates.Effective.Grid

private theorem coefficients_code (β : ℝ) :
    coefficients (minimalPolynomialCode β) =
      (List.range ((minpoly ℤ β).natDegree + 1)).map (minpoly ℤ β).coeff := by
  simp [coefficients, minimalPolynomialCode]

theorem degree_code (β : ℝ) :
    degree (minimalPolynomialCode β) = pisotDegree β := by
  simp [degree, coefficients_code, pisotDegree]

/-- The first component is a positive denominator for the scaled value in the second. -/
private theorem horner_value {m : ℕ} (hm : 0 < m) (z : Point) (n : ℕ) (f : ℕ → ℤ) :
    let u := horner m z ((List.range n).map f)
    0 < u.1 ∧ value u.2 = (u.1 : ℂ) * ∑ i ∈ Finset.range n, (f i : ℂ) * point m z ^ i := by
  induction n generalizing f with
  | zero => simp [horner, value]
  | succ n ih =>
    let s := horner m z ((List.range n).map (f ∘ Nat.succ))
    have h := ih (f ∘ Nat.succ)
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
    change 0 < (step m z (f 0) s).1 ∧ value (step m z (f 0) s).2 =
      ((step m z (f 0) s).1 : ℂ) * _
    refine ⟨Nat.mul_pos hm h.1, ?_⟩
    have hmul : (m : ℂ) * point m z = value z :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')
    rw [value_step, h.2, Finset.sum_range_succ', ← hmul]
    simp only [step, Nat.cast_mul, pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero,
      mul_one, Function.comp_apply]
    ring

theorem passes_iff (β : ℝ) {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (z : Point) :
    passes (minimalPolynomialCode β) t m z ↔
      ‖Polynomial.aeval (point m z) (minpoly ℤ β)‖ ≤ (1 / (t : ℝ)) ^ pisotDegree β := by
  let u := horner m z (coefficients (minimalPolynomialCode β))
  have hu : 0 < u.1 ∧ value u.2 = (u.1 : ℂ) * Polynomial.aeval (point m z) (minpoly ℤ β) := by
    dsimp only [u]
    rw [coefficients_code, Polynomial.aeval_eq_sum_range]
    simp only [zsmul_eq_mul]
    exact horner_value hm z _ _
  change normSq u.2 * (t ^ degree (minimalPolynomialCode β) * t ^ degree (minimalPolynomialCode β))
    ≤ u.1 * u.1 ↔ _
  rw [degree_code, ← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow, normSq_cast, hu.2, Complex.norm_mul, Complex.norm_natCast]
  have hp : 0 < (u.1 : ℝ) := Nat.cast_pos.mpr hu.1
  conv_rhs => rw [div_pow, one_pow, le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ hp,
    ← sq_le_sq₀ (by positivity) (by positivity)]
  apply iff_of_eq
  congr 1 <;> ring

end LambertDigits.Pisot.Rates.Effective.Grid
