import LambertDigits.Applications.Extensions.ThinKernelChanges
import LambertDigits.Applications.Extensions.ReciprocalConvergence

/-! All-index Binet kernels. The branch depends on
epsilon^a, so arbitrary even composite indices are retained exactly. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Twist
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:prime-index (Corollary 9.18), precisely the indices on
which the negative-sign conjugate has a negative power.
-/
def negativeOddIndices (ε : ℤ) : Set ℕ := {a | ε = -1 ∧ Odd a}

/-- Paper: cor:prime-index (Corollary 9.18), a genuine support restriction
of signed index coefficients; no restriction is imposed on the given set A.
-/
def restrictCoefficient (E : Set ℕ) (c : ℕ → ℤ) (a : ℕ) : ℤ :=
  if a ∈ E then c a else 0

/-- Paper: cor:prime-index (Corollary 9.18), restriction preserves the
unit coefficient bound used in the absolutely convergent row identities.
-/
theorem restrictCoefficientBound (E : Set ℕ) (c : ℕ → ℤ)
    (hc : ∀ a : ℕ, |(c a : ℝ)| ≤ 1) (a : ℕ) :
    |(restrictCoefficient E c a : ℝ)| ≤ 1 := by
  by_cases ha : a ∈ E <;> simp [restrictCoefficient, ha, hc a]

/-- Paper: cor:prime-index (Corollary 9.18), either parity branch is
thin because its absolute reciprocal mass is bounded by the original one.
-/
theorem restrictCoefficientThin (E : Set ℕ) (c : ℕ → ℤ)
    (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    Summable (fun a : ℕ => |(restrictCoefficient E c a : ℝ)| / a) := by
  apply hc.of_nonneg_of_le (fun _ => by positivity)
  intro a
  by_cases ha : a ∈ E
  · simp [restrictCoefficient, ha]
  · simp only [restrictCoefficient, if_neg ha, Int.cast_zero, abs_zero, zero_div]
    positivity

/-- Paper: cor:prime-index (Corollary 9.18), Binet's U-kernel at every
natural index, with epsilon^a retained in its correct parity branch.
-/
theorem quadraticUReciprocalByParity {k ε : ℤ} (hp : QuadraticParameters k ε)
    (a : ℕ) :
    (1 : ℝ) / (quadraticU k ε a : ℝ) = Real.sqrt (quadraticDiscriminant k ε) *
      (if a ∈ negativeOddIndices ε then
        1 / (quadraticBeta k ε ^ a + (quadraticBeta k ε ^ a)⁻¹)
      else 1 / (quadraticBeta k ε ^ a - (quadraticBeta k ε ^ a)⁻¹)) := by
  rcases hp with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · rw [LambertDigits.NumberFields.Quadratic.quadraticU_reciprocal_negative hk]
    by_cases ha : Even a
    · simp [negativeOddIndices, ha, Nat.not_odd_iff_even.mpr ha]
    · simp [negativeOddIndices, ha, Nat.not_even_iff_odd.mp ha]
  · have hp : QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
    have hc : (k : ℝ) - quadraticBeta k 1 = (quadraticBeta k 1)⁻¹ := by
      simpa only [Int.cast_one, one_div] using
        quadratic_conjugate_eq_div (one_lt_quadraticBeta hp) (quadraticBeta_root hp)
    rw [quadraticU_binet hp, hc, inv_pow]
    norm_num [negativeOddIndices, div_eq_mul_inv, mul_inv_rev]

/-- Paper: cor:prime-index (Corollary 9.18), the corresponding all-index
V-kernel, including the opposite placement of the two parity branches.
-/
theorem quadraticVReciprocalByParity {k ε : ℤ} (hp : QuadraticParameters k ε)
    (a : ℕ) :
    (1 : ℝ) / (quadraticV k ε a : ℝ) =
      (if a ∈ negativeOddIndices ε then
        1 / (quadraticBeta k ε ^ a - (quadraticBeta k ε ^ a)⁻¹)
      else 1 / (quadraticBeta k ε ^ a + (quadraticBeta k ε ^ a)⁻¹)) := by
  rcases hp with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · rw [LambertDigits.NumberFields.Quadratic.quadraticV_reciprocal_negative hk]
    by_cases ha : Even a
    · simp [negativeOddIndices, ha, Nat.not_odd_iff_even.mpr ha]
    · simp [negativeOddIndices, ha, Nat.not_even_iff_odd.mp ha]
  · have hp : QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
    have hc : (k : ℝ) - quadraticBeta k 1 = (quadraticBeta k 1)⁻¹ := by
      simpa only [Int.cast_one, one_div] using
        quadratic_conjugate_eq_div (one_lt_quadraticBeta hp) (quadraticBeta_root hp)
    rw [quadraticV_binet (quadraticBeta_root hp), hc, inv_pow]
    norm_num [negativeOddIndices]

/-- Paper: cor:prime-index (Corollary 9.18), the full U reciprocal series
is summable before any subset of its original indices is selected.
-/
theorem quadraticUReciprocalSummable {k ε : ℤ} (hp : QuadraticParameters k ε) :
    Summable (fun a : ℕ+ => (1 : ℝ) / (quadraticU k ε (a : ℕ) : ℝ)) := by
  rcases hp with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · exact LambertDigits.NumberFields.Quadratic.summable_quadraticU_negative hk
  · exact LambertDigits.Pisot.Transfer.summable_quadraticU_positive_sign hk

/-- Paper: cor:prime-index (Corollary 9.18), the full V reciprocal series
is summable for either permitted recurrence sign.
-/
theorem quadraticVReciprocalSummable {k ε : ℤ} (hp : QuadraticParameters k ε) :
    Summable (fun a : ℕ+ => (1 : ℝ) / (quadraticV k ε (a : ℕ) : ℝ)) := by
  rcases hp with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · exact LambertDigits.NumberFields.Quadratic.summable_quadraticV_negative hk
  · have hp : QuadraticParameters k 1 := Or.inr ⟨rfl, hk⟩
    apply (LambertDigits.NumberFields.Quadratic.summable_plusKernel (one_lt_quadraticBeta hp)).congr
    intro a
    simpa [negativeOddIndices] using (quadraticVReciprocalByParity hp (a : ℕ)).symm

/-- Paper: cor:prime-index (Corollary 9.18), bounded signed weights may
be put on all U indices, not only on odd primes.
-/
theorem quadraticWeightedUSummable {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hc : ∀ a : ℕ, |(c a : ℝ)| ≤ 1) :
    Summable (fun a : ℕ+ => (c (a : ℕ) : ℝ) *
      ((1 : ℝ) / (quadraticU k ε (a : ℕ) : ℝ))) := by
  apply (quadraticUReciprocalSummable hp).norm.of_norm_bounded
  intro a
  simp only [norm_mul, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc (a : ℕ)) (abs_nonneg _)

/-- Paper: cor:prime-index (Corollary 9.18), bounded signed weights may
likewise be put on all V indices.
-/
theorem quadraticWeightedVSummable {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hc : ∀ a : ℕ, |(c a : ℝ)| ≤ 1) :
    Summable (fun a : ℕ+ => (c (a : ℕ) : ℝ) *
      ((1 : ℝ) / (quadraticV k ε (a : ℕ) : ℝ))) := by
  apply (quadraticVReciprocalSummable hp).norm.of_norm_bounded
  intro a
  simp only [norm_mul, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc (a : ℕ)) (abs_nonneg _)

/-- Paper: cor:prime-index (Corollary 9.18), the all-index U change is
the exact sum of its two periodic geometric kernels, followed by gamma.
-/
theorem quadraticWeightedUIdentity {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hc : ∀ a : ℕ, |(c a : ℝ)| ≤ 1) :
    (∑' a : ℕ+, (c (a : ℕ) : ℝ) * ((1 : ℝ) / (quadraticU k ε (a : ℕ) : ℝ))) =
      Real.sqrt (quadraticDiscriminant k ε) *
        (periodicKernelSeries (quadraticBeta k ε)
          (restrictCoefficient ((negativeOddIndices ε)ᶜ) c) chiOdd +
         periodicKernelSeries (quadraticBeta k ε)
          (restrictCoefficient (negativeOddIndices ε) c) chiFour) := by
  let c₀ := restrictCoefficient ((negativeOddIndices ε)ᶜ) c
  let c₁ := restrictCoefficient (negativeOddIndices ε) c
  have h₀ := summable_weighted_lambert_rows (one_lt_quadraticBeta hp)
    c₀ (fun j => chiOdd (j : ℤ)) (restrictCoefficientBound _ c hc)
    (fun j => chiOdd_abs_le_one j)
  have h₁ := summable_weighted_lambert_rows (one_lt_quadraticBeta hp)
    c₁ (fun j => chiFour (j : ℤ)) (restrictCoefficientBound _ c hc)
    (fun j => chiFour_abs_le_one j)
  change _ = _ * ((∑' a : ℕ+, (c₀ (a : ℕ) : ℝ) * _) +
    (∑' a : ℕ+, (c₁ (a : ℕ) : ℝ) * _))
  rw [← h₀.tsum_add h₁, ← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [chiOdd_lambert_row (one_lt_quadraticBeta hp) a,
    chiFour_lambert_row (one_lt_quadraticBeta hp) a, quadraticUReciprocalByParity hp]
  by_cases ha : (a : ℕ) ∈ negativeOddIndices ε <;>
    simp [c₀, c₁, restrictCoefficient, ha, mul_assoc, mul_comm, mul_left_comm]

/-- Paper: cor:prime-index (Corollary 9.18), the exact opposite placement
of the same two periodic kernels gives the all-index V change.
-/
theorem quadraticWeightedVIdentity {k ε : ℤ} (hp : QuadraticParameters k ε)
    (c : ℕ → ℤ) (hc : ∀ a : ℕ, |(c a : ℝ)| ≤ 1) :
    (∑' a : ℕ+, (c (a : ℕ) : ℝ) * ((1 : ℝ) / (quadraticV k ε (a : ℕ) : ℝ))) =
      periodicKernelSeries (quadraticBeta k ε)
        (restrictCoefficient ((negativeOddIndices ε)ᶜ) c) chiFour +
      periodicKernelSeries (quadraticBeta k ε)
        (restrictCoefficient (negativeOddIndices ε) c) chiOdd := by
  let c₀ := restrictCoefficient ((negativeOddIndices ε)ᶜ) c
  let c₁ := restrictCoefficient (negativeOddIndices ε) c
  have h₀ := summable_weighted_lambert_rows (one_lt_quadraticBeta hp)
    c₀ (fun j => chiFour (j : ℤ)) (restrictCoefficientBound _ c hc)
    (fun j => chiFour_abs_le_one j)
  have h₁ := summable_weighted_lambert_rows (one_lt_quadraticBeta hp)
    c₁ (fun j => chiOdd (j : ℤ)) (restrictCoefficientBound _ c hc)
    (fun j => chiOdd_abs_le_one j)
  change _ = (∑' a : ℕ+, (c₀ (a : ℕ) : ℝ) * _) +
    (∑' a : ℕ+, (c₁ (a : ℕ) : ℝ) * _)
  rw [← h₀.tsum_add h₁]
  apply tsum_congr
  intro a
  rw [chiFour_lambert_row (one_lt_quadraticBeta hp) a,
    chiOdd_lambert_row (one_lt_quadraticBeta hp) a, quadraticVReciprocalByParity hp]
  by_cases ha : (a : ℕ) ∈ negativeOddIndices ε <;>
    simp [c₀, c₁, restrictCoefficient, ha]

end LambertDigits.Applications.Extensions
