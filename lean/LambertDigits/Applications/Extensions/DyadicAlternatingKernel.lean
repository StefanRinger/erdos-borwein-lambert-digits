import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-! Exact finite dyadic character calculations for.
-/

noncomputable section
open scoped BigOperators
open Finset
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the finite alternating
geometric sum paired at consecutive even and odd indices. -/
theorem pairedGeometricSum (z : ℂ) (N : ℕ) :
    (∑ k ∈ range (2 * N), (-z) ^ k) =
      (1 - z) * ∑ l ∈ range N, (z ^ 2) ^ l := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [hN, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [pow_succ, pow_mul, neg_sq]
    ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), a paired norm bound
which is uniform in the number of terms. -/
theorem pairedGeometricSumNormLe (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ k ∈ range (2 * N), (-z) ^ k‖ ≤ ‖1 - z‖ * (N : ℝ) := by
  rw [pairedGeometricSum, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖∑ l ∈ range N, (z ^ 2) ^ l‖ ≤ ∑ l ∈ range N, ‖(z ^ 2) ^ l‖ :=
      norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), normalized alternating
mean of the powers of a complex number. -/
def alternatingComplexMean (R : ℕ) (z : ℂ) : ℂ :=
  (∑ k ∈ range (2 ^ R), (-z) ^ k) / (2 : ℂ) ^ R

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact dyadic
root in the original Fourier formula. -/
def dyadicFourierRoot (j u : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) / (2 : ℂ) ^ j))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), quantitative
alternating mean bound before substituting the dyadic root. -/
theorem alternatingComplexMeanNormLe (R : ℕ) (hR : 1 ≤ R)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖alternatingComplexMean R z‖ ≤ ‖1 - z‖ / 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
  rw [alternatingComplexMean, norm_div, norm_pow]
  norm_num only [Complex.norm_ofNat]
  have hp : (2 : ℕ) ^ (1 + r) = 2 * 2 ^ r := by rw [pow_add]; simp
  rw [hp]
  have h := pairedGeometricSumNormLe z hz (2 ^ r)
  have hden : 0 < (2 : ℝ) ^ (1 + r) := by positivity
  apply (div_le_iff₀ hden).2
  convert h using 1 <;>
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_one] <;> ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), cancellation of
the constant Fourier terms over a positive dyadic block. -/
theorem alternatingComplexMeanOne (R : ℕ) (hR : 1 ≤ R) :
    alternatingComplexMean R 1 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hR
  unfold alternatingComplexMean
  rw [pow_add, pow_one, pairedGeometricSum]
  simp

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the first dyadic
column contributes exactly one. -/
theorem alternatingComplexMeanNegOne (R : ℕ) :
    alternatingComplexMean R (-1) = 1 := by
  simp [alternatingComplexMean]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), actual odd marks
give primitive dyadic roots. -/
theorem dyadicFourierRootPrimitive (j u : ℕ) (hu : Odd u) :
    IsPrimitiveRoot (dyadicFourierRoot j u) (2 ^ j) := by
  simpa only [dyadicFourierRoot, Nat.cast_pow, Nat.cast_ofNat] using
    Complex.isPrimitiveRoot_exp_of_coprime u (2 ^ j)
      (by positivity) (hu.coprime_two_right.pow_right j)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact first-column
alternating cosine coefficient. -/
theorem dyadicAlternatingFirst (R u : ℕ) (hu : Odd u) :
    alternatingComplexMean R (dyadicFourierRoot 1 u) = 1 := by
  have h := dyadicFourierRootPrimitive 1 u hu
  norm_num only [pow_one] at h
  rw [h.eq_neg_one_of_two_right, alternatingComplexMeanNegOne]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact finite
orthogonality for all later columns lying inside the averaging block. -/
theorem dyadicAlternatingMiddle (R j u : ℕ) (hj : 2 ≤ j) (hjR : j ≤ R)
    (hu : Odd u) : alternatingComplexMean R (dyadicFourierRoot j u) = 0 := by
  let z := dyadicFourierRoot j u
  have hz : IsPrimitiveRoot z (2 ^ j) := dyadicFourierRootPrimitive j u hu
  have hz2 : z ≠ -1 := by
    intro heq
    have hd := hz.dvd_of_pow_eq_one 2 (by simp [heq])
    have hle : 2 ^ j ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
           _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    omega
  have hneg : -z ≠ 1 := by intro h; apply hz2; linear_combination -h
  have hzR : z ^ (2 ^ R) = 1 :=
    hz.pow_eq_one_iff_dvd _ |>.2 (Nat.pow_dvd_pow 2 hjR)
  have hR : 1 ≤ R := by omega
  have heven : Even (2 ^ R) := (even_two.pow_of_ne_zero (by omega))
  have hnegR : (-z) ^ (2 ^ R) = 1 := by rw [heven.neg_pow, hzR]
  unfold alternatingComplexMean
  rw [geom_sum_eq hneg, hnegR]
  simp

end LambertDigits.Applications.Extensions
