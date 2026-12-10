import LambertDigits.Divisors.PolynomialLambert
import LambertDigits.Divisors.Moments
import LambertDigits.Thin.Series

/-! # Integer displacements under polynomial coefficient bounds

The displacement and its integer quotient are the existing objects. This
module supplies their absolute convergence under the large-divisor moment
condition and proves the same exact identities without a thinness input.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical LambertDigits.Thin LambertDigits.Averages
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- Polynomial coefficient growth, derived from the moment condition. -/
def CoefficientPolynomialBound (c : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ,
    ∀ n : ℕ, 0 < n → |(c n : ℝ)| ≤ C * (n : ℝ) ^ e

/-- The moment condition supplies polynomial coefficient growth. -/
theorem coefficientPolynomialBound_of_moment {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hc : HasLargeDivisorMoment c α) :
    CoefficientPolynomialBound c := coefficient_polynomial_bound hα hc

/-- Absolute convergence with the unused zero coefficient retained. -/
theorem summable_lambertSeries {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) :
    Summable (fun a : ℕ => (c a : ℝ) / ((B : ℝ) ^ a - 1)) := by
  obtain ⟨C, hC, e, hb⟩ := hc
  exact summable_pnat_iff_summable_nat.mp
    (summable_lambertValue_terms (by exact_mod_cast hB) hb)

/-- Absolute Lambert weights converge under polynomial growth. -/
theorem summable_abs_lambertSeries {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) :
    Summable (fun a : ℕ => |(c a : ℝ)| / ((B : ℝ) ^ a - 1)) := by
  simpa only [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (lambert_denominator_nonneg hB _)]
    using (summable_lambertSeries hB hc).norm

/-- The natural and positive-index Lambert values coincide. -/
theorem lambertSeries_eq_lambertValue {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) :
    lambertSeries B c = lambertValue (B : ℝ) c := by
  unfold lambertSeries lambertValue
  rw [← tsum_zero_pnat_eq_tsum_nat (summable_lambertSeries hB hc)]
  simp

/-- Fixed-time absolute displacements are dominated by Lambert weights. -/
theorem summable_thinMajorant {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) (N : ℕ) :
    Summable (fun a : ℕ => |(c a : ℝ)| * displacementKernel B N a) := by
  apply ((summable_abs_lambertSeries hB hc).mul_left ((B : ℝ)^N-1)).of_nonneg_of_le
  · intro a
    exact mul_nonneg (abs_nonneg _) (displacementKernel_nonneg hB N a)
  · intro a
    have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    have hp : (B : ℝ)^(N % a)-1 ≤ (B : ℝ)^N-1 :=
      sub_le_sub_right (pow_le_pow_right₀ hb (Nat.mod_le N a)) 1
    have hd := div_le_div_of_nonneg_right hp (lambert_denominator_nonneg hB a)
    calc
      _ ≤ |(c a : ℝ)| * (((B : ℝ)^N-1)/((B : ℝ)^a-1)) :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = _ := by ring

theorem summable_thinDisplacement {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) (N : ℕ) :
    Summable (fun a : ℕ => (c a : ℝ) * displacementKernel B N a) := by
  apply (summable_thinMajorant hB hc N).of_norm_bounded
  intro a
  simp only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (displacementKernel_nonneg hB N a)]
  exact le_rfl

theorem abs_thinDisplacement_le {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) (N : ℕ) :
    |thinDisplacement B c N| ≤ thinMajorant B c N := by
  simpa only [thinDisplacement, thinMajorant, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (displacementKernel_nonneg hB N _)]
    using norm_tsum_le_tsum_norm (summable_thinDisplacement hB hc N).norm

/-- Equation (9.1), shared unchanged by both parts of Proposition.
-/
theorem thin_displacement_integer {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) (N : ℕ) :
    ∃ z : ℤ, ((B : ℝ) ^ N - 1) * lambertSeries B c - thinDisplacement B c N = z := by
  refine ⟨∑ a ∈ range (N + 1), c a * LambertDigits.Averages.orbInt B a N, ?_⟩
  have hs₁ := (summable_lambertSeries hB hc).mul_left ((B : ℝ) ^ N - 1)
  have hs₂ := summable_thinDisplacement hB hc N
  have hid : ((B : ℝ) ^ N - 1) * lambertSeries B c - thinDisplacement B c N =
      ∑' a : ℕ, ((c a * LambertDigits.Averages.orbInt B a N : ℤ) : ℝ) := by
    rw [lambertSeries, thinDisplacement, ← tsum_mul_left, ← hs₁.tsum_sub hs₂]
    exact tsum_congr (displacement_term_identity hB c N)
  rw [hid, Int.cast_sum]
  apply tsum_eq_sum
  intro a ha
  have hNa : N < a := by
    simp only [mem_range] at ha
    omega
  rw [LambertDigits.Averages.orbInt_eq_zero (B := B) hNa, mul_zero, Int.cast_zero]

/-- Infinite support gives a strictly positive term beyond the current time.
This is the positivity step of Proposition, before its rational contradiction.
-/
theorem thinDisplacement_pos_of_nonneg_tail {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    {k N : ℕ} (hN : 0 < N)
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    0 < thinDisplacement B c N := by
  obtain ⟨a, ha, hlarge⟩ := hinf.exists_gt (max k N)
  have hka : k < a := (le_max_left k N).trans_lt hlarge
  have hNa : N < a := (le_max_right k N).trans_lt hlarge
  have hca : 0 < (c a : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (hpos a hka) (Ne.symm ha)
  exact (summable_thinDisplacement hB hc N).tsum_pos
    (displacement_term_nonneg_of_nonneg_tail hB hpos hdiv) a
    (mul_pos hca (displacementKernel_pos_of_lt hB hN hNa))

theorem thinDisplacement_pos_multiples {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : CoefficientPolynomialBound c) (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    {k Q t : ℕ} (hQ : 0 < Q) (ht : 0 < t)
    (hpos : ∀ a : ℕ, k < a → 0 ≤ c a)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ Q) :
    0 < thinDisplacement B c (Q * t) := by
  apply thinDisplacement_pos_of_nonneg_tail hB hc hinf (Nat.mul_pos hQ ht) hpos
  intro a ha hak
  exact dvd_trans (hdiv a ha hak) (dvd_mul_right Q t)

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.coefficientPolynomialBound_of_moment
#print axioms LambertDigits.Divisors.summable_lambertSeries
#print axioms LambertDigits.Divisors.summable_abs_lambertSeries
#print axioms LambertDigits.Divisors.lambertSeries_eq_lambertValue
#print axioms LambertDigits.Divisors.summable_thinMajorant
#print axioms LambertDigits.Divisors.summable_thinDisplacement
#print axioms LambertDigits.Divisors.abs_thinDisplacement_le
#print axioms LambertDigits.Divisors.thin_displacement_integer
#print axioms LambertDigits.Divisors.thinDisplacement_pos_of_nonneg_tail
#print axioms LambertDigits.Divisors.thinDisplacement_pos_multiples
