import LambertDigits.Divisors.ComparisonFilters
import LambertDigits.Primes.Shifted.SubpolynomialIsolation

/-! # Subpolynomial comparison growth for bounded divisor coefficients -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Divisors
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false

/-- A bounded integer divisor coefficient gives at most the ordinary
number of divisors, at every actual finite pattern. -/
theorem patternCoefficient_le_divisor_count
    (c : ℕ → ℤ) (χ : ℤ → ℤ)
    (hc : ∀ a, |(c a : ℝ)|≤1) (hχ : ∀ z, |(χ z : ℝ)|≤1)
    (r : PositiveResidues) (D : ℤ → ℕ) (d : ℕ) (h : ℤ) :
    |(patternCoefficient c r D χ d h : ℝ)| ≤ ((D h).divisors.card : ℝ) := by
  have hs : |(patternDivisorSum c r (D h) h : ℝ)| ≤ ((D h).divisors.card : ℝ) := by
    unfold patternDivisorSum
    rw [Int.cast_sum]
    calc
      _ ≤ ∑ a ∈ (D h).divisors, |((if patternDivides r a h then c a else 0 : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ (D h).divisors, (1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        split_ifs
        · exact hc a
        · norm_num
      _ = _ := by simp
  unfold patternCoefficient
  rw [Int.cast_mul, abs_mul]
  exact (mul_le_mul (hχ _) hs (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)

/-- Each complete comparison difference has an arbitrarily small
positive polynomial exponent, uniformly in the chosen prime power. -/
theorem bounded_comparison_subpolynomial
    (c : ℕ → ℤ) (χ : ℤ → ℤ)
    (hc : ∀ a, |(c a : ℝ)|≤1) (hχ : ∀ z, |(χ z : ℝ)|≤1)
    {κ : ℝ} (hκ : 0<κ) :
    ∃ C : ℝ, 0<C ∧ ∀ d m p v : ℕ,
      0<m → p.Prime → 1≤v → m.factorization p=v → ∀ h : ℤ,
      |(comparisonCoefficientDifference c χ d m p v h : ℝ)| ≤
        C*((m : ℝ)+2)^κ*(1+(h.natAbs : ℝ))^κ := by
  obtain ⟨C,hC,hdivisor⟩ := LambertDigits.Thin.divisor_count_le_rpow (κ/6) (by positivity)
  refine ⟨2*C*8^(κ/6), by positivity, ?_⟩
  intro d m p v hm hp hv hmv h
  let D := comparisonDivisor m (centerShift p v)
  have hD : 0<D h := comparisonDivisor_pos hm _ h
  have hbase := patternCoefficient_le_divisor_count c χ hc hχ (baseResidues m) D d h
  have hchanged := patternCoefficient_le_divisor_count c χ hc hχ (changedResidues m p v) D d h
  have hcount := hdivisor (D h) hD
  have hpower : (D h : ℝ)^(κ/6) ≤
      8^(κ/6)*((m : ℝ)+2)^κ*(1+(h.natAbs : ℝ))^κ := by
    calc
      _ ≤ (8*((m : ℝ)+2)^6*(1+(h.natAbs : ℝ))^6)^(κ/6) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (comparisonDivisor_real_bound hm hp hv hmv h)
          (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        have hp (x : ℝ) (hx : 0≤x) : (x^6)^(κ/6)=x^κ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
          congr 1
          push_cast
          ring
        rw [hp _ (by positivity), hp _ (by positivity)]
  unfold comparisonCoefficientDifference
  rw [Int.cast_sub]
  calc
    _ ≤ 2*((D h).divisors.card : ℝ) := (abs_sub _ _).trans (by linarith)
    _ ≤ 2*(C*(D h : ℝ)^(κ/6)) := mul_le_mul_of_nonneg_left hcount (by norm_num)
    _ ≤ 2*(C*(8^(κ/6)*((m : ℝ)+2)^κ*(1+(h.natAbs : ℝ))^κ)) := by gcongr
    _ = _ := by ring

/-- The sum of both comparison coefficient differences. -/
def mixedComparisonDifference (c e : ℕ → ℤ) (χ ψ : ℤ → ℤ)
    (d m p v : ℕ) (h : ℤ) : ℤ :=
  comparisonCoefficientDifference c χ d m p v h+
    comparisonCoefficientDifference e ψ d m p v h

/-- Both bounded divisor kernels have a common subpolynomial majorant. -/
theorem mixed_comparison_subpolynomial
    (c e : ℕ → ℤ) (χ ψ : ℤ → ℤ)
    (hc : ∀ a, |(c a : ℝ)|≤1) (he : ∀ a, |(e a : ℝ)|≤1)
    (hχ : ∀ z, |(χ z : ℝ)|≤1) (hψ : ∀ z, |(ψ z : ℝ)|≤1)
    {κ : ℝ} (hκ : 0<κ) :
    ∃ C : ℝ, 0<C ∧ ∀ d m p v : ℕ,
      0<m → p.Prime → 1≤v → m.factorization p=v → ∀ h : ℤ,
      |(mixedComparisonDifference c e χ ψ d m p v h : ℝ)| ≤
        C*((m : ℝ)+2)^κ*(1+(h.natAbs : ℝ))^κ := by
  obtain ⟨C,hC,hc'⟩ := bounded_comparison_subpolynomial c χ hc hχ hκ
  obtain ⟨E,hE,he'⟩ := bounded_comparison_subpolynomial e ψ he hψ hκ
  refine ⟨C+E, add_pos hC hE, ?_⟩
  intro d m p v hm hp hv hmv h
  unfold mixedComparisonDifference
  rw [Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add (hc' d m p v hm hp hv hmv h)
    (he' d m p v hm hp hv hmv h)).trans_eq (by ring))

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.patternCoefficient_le_divisor_count
#print axioms LambertDigits.Primes.Shifted.bounded_comparison_subpolynomial
#print axioms LambertDigits.Primes.Shifted.mixed_comparison_subpolynomial
