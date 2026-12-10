import LambertDigits.Divisors.ComparisonCoefficients

/-! # Uniform polynomial growth of the comparison coefficients

The constants depend only on the moment condition and the bounded
periodic multiplier, and are uniform in the center and prime power.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- The complete integer coefficient difference of the first comparison. -/
def comparisonCoefficientDifference (c : ℕ → ℤ) (χ : ℤ → ℤ)
    (d m p v : ℕ) (h : ℤ) : ℤ :=
  patternCoefficient c (baseResidues m) (comparisonDivisor m (centerShift p v)) χ d h -
    patternCoefficient c (changedResidues m p v)
      (comparisonDivisor m (centerShift p v)) χ d h

/-- The common divisor bound factors into fixed polynomials in the center and shift. -/
theorem comparisonDivisor_real_bound
    {m p v : ℕ} (hm : 0 < m) (hp : p.Prime) (hv : 1 ≤ v)
    (hmv : m.factorization p = v) (h : ℤ) :
    (comparisonDivisor m (centerShift p v) h : ℝ) ≤
      8 * ((m : ℝ) + 2) ^ 6 * (1 + (h.natAbs : ℝ)) ^ 6 := by
  have hD := (comparison_pattern_divisor_bound hm hp hv hmv h).2.1
  have hDR : (comparisonDivisor m (centerShift p v) h : ℝ) ≤
      8 * (2 + (m : ℝ) + (h.natAbs : ℝ)) ^ 6 := by exact_mod_cast hD
  have hbase : 2 + (m : ℝ) + (h.natAbs : ℝ) ≤
      ((m : ℝ) + 2) * (1 + (h.natAbs : ℝ)) := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)
      (Nat.cast_nonneg h.natAbs : (0 : ℝ) ≤ h.natAbs)]
  calc
    _ ≤ 8 * (2 + (m : ℝ) + (h.natAbs : ℝ)) ^ 6 := hDR
    _ ≤ 8 * (((m : ℝ) + 2) * (1 + (h.natAbs : ℝ))) ^ 6 := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- A polynomial positive-divisor bound controls any of the comparison coefficients. -/
theorem comparison_pattern_coefficient_bound
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {C J : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hχ : ∀ z, |(χ z : ℝ)| ≤ J) (e : ℕ)
    (hpoly : ∀ n : ℕ, 0 < n → positiveDivisorTail c 0 n ≤ C * (n : ℝ) ^ e)
    (r : PositiveResidues) (d : ℕ) {m p v : ℕ}
    (hm : 0 < m) (hp : p.Prime) (hv : 1 ≤ v)
    (hmv : m.factorization p = v) (h : ℤ)
    (hdiv : ∀ a, patternDivides r a h → a ∣ comparisonDivisor m (centerShift p v) h) :
    |(patternCoefficient c r (comparisonDivisor m (centerShift p v)) χ d h : ℝ)| ≤
      (J * C * 8 ^ e) * ((m : ℝ) + 2) ^ (6 * e) *
        (1 + (h.natAbs : ℝ)) ^ (6 * e) := by
  have hD := comparisonDivisor_pos hm (centerShift p v) h
  have hsum := (abs_patternDivisorSum_le c r hD h hdiv).trans (hpoly _ hD)
  unfold patternCoefficient
  rw [Int.cast_mul, abs_mul]
  calc
    _ ≤ J * (C * (comparisonDivisor m (centerShift p v) h : ℝ) ^ e) :=
      mul_le_mul (hχ _) hsum (abs_nonneg _) hJ
    _ ≤ J * (C * (8 * ((m : ℝ) + 2) ^ 6 * (1 + (h.natAbs : ℝ)) ^ 6) ^ e) := by
      gcongr
      exact comparisonDivisor_real_bound hm hp hv hmv h
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring

/-- The full difference has a uniform polynomial majorant; no sparse-support
assumption is needed for this first comparison. -/
theorem comparison_difference_polynomial_growth
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 < J) (hχ : ∀ z, |(χ z : ℝ)| ≤ J) :
    ∃ B : ℝ, 0 < B ∧ ∃ e : ℕ,
      ∀ (d m p v : ℕ), 0 < m → p.Prime → 1 ≤ v → m.factorization p = v →
      ∀ h : ℤ, |(comparisonCoefficientDifference c χ d m p v h : ℝ)| ≤
        B * ((m : ℝ) + 2) ^ e * (1 + (h.natAbs : ℝ)) ^ e := by
  obtain ⟨C, hC, e, hpoly⟩ := moment_polynomial_bound hα hc
  refine ⟨2 * (J * C * 8 ^ e), by positivity, 6 * e, ?_⟩
  intro d m p v hm hp hv hmv h
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hbase := comparison_pattern_coefficient_bound c χ hC.le hJ.le hχ e hpoly
    (baseResidues m) d hm hp hv hmv h (base_pattern_divisor_bound m (centerShift p v) h)
  have hchanged := comparison_pattern_coefficient_bound c χ hC.le hJ.le hχ e hpoly
    (changedResidues m p v) d hm hp hv hmv h
    (changed_pattern_divisor_bound m p v hp hpm h)
  unfold comparisonCoefficientDifference
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add hbase hchanged).trans_eq (by ring))

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.comparisonDivisor_real_bound
#print axioms LambertDigits.Divisors.comparison_pattern_coefficient_bound
#print axioms LambertDigits.Divisors.comparison_difference_polynomial_growth
