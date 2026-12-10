import LambertDigits.Pisot.Twist.Definitions
import LambertDigits.Pisot.Twist.PrimeLambert

/-! # Binet identities for the four prime-index reciprocal sums

The odd-prime parts use the two already convergent kernels. The omitted
index two is retained as an explicit rational number, not discarded.
-/

noncomputable section
open LambertDigits.Pisot.Transfer
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def primeUTwoTerm (k : ℤ) (A : Set ℕ) : ℚ :=
  if 2 ∈ A then (k : ℚ)⁻¹ else 0

def primeVTwoTerm (k ε : ℤ) (A : Set ℕ) : ℚ :=
  if 2 ∈ A then ((k ^ 2 - 2 * ε : ℤ) : ℚ)⁻¹ else 0

theorem quadraticU_two (k ε : ℤ) : quadraticU k ε 2 = k := by
  simp [quadraticU]

theorem quadraticV_two (k ε : ℤ) : quadraticV k ε 2 = k ^ 2 - 2 * ε := by
  simp [quadraticV]
  ring

theorem quadratic_conjugate_pow_odd {k ε : ℤ} (hp : QuadraticParameters k ε)
    {n : ℕ} (hn : Odd n) :
    ((k : ℝ) - quadraticBeta k ε) ^ n =
      (ε : ℝ) * (quadraticBeta k ε ^ n)⁻¹ := by
  rw [quadratic_conjugate_eq_div (one_lt_quadraticBeta hp) (quadraticBeta_root hp),
    div_pow, div_eq_mul_inv]
  have he : (ε : ℝ) ^ n = ε := by
    rcases quadraticParameters_sign hp with rfl | rfl <;> simp [hn.neg_one_pow]
  rw [he]

theorem quadraticU_odd_reciprocal {k ε : ℤ} (hp : QuadraticParameters k ε)
    {n : ℕ} (hn : Odd n) :
    (1 : ℝ) / (quadraticU k ε n : ℝ) =
      Real.sqrt (quadraticDiscriminant k ε) *
        (if ε = -1 then
          1 / (quadraticBeta k ε ^ n + (quadraticBeta k ε ^ n)⁻¹)
        else 1 / (quadraticBeta k ε ^ n - (quadraticBeta k ε ^ n)⁻¹)) := by
  rw [quadraticU_binet hp, quadratic_conjugate_pow_odd hp hn]
  rcases quadraticParameters_sign hp with rfl | rfl <;>
    norm_num [div_eq_mul_inv, mul_inv_rev]

theorem quadraticV_odd_reciprocal {k ε : ℤ} (hp : QuadraticParameters k ε)
    {n : ℕ} (hn : Odd n) :
    (1 : ℝ) / (quadraticV k ε n : ℝ) =
        (if ε = -1 then
          1 / (quadraticBeta k ε ^ n - (quadraticBeta k ε ^ n)⁻¹)
        else 1 / (quadraticBeta k ε ^ n + (quadraticBeta k ε ^ n)⁻¹)) := by
  rw [quadraticV_binet (quadraticBeta_root hp), quadratic_conjugate_pow_odd hp hn]
  rcases quadraticParameters_sign hp with rfl | rfl <;> norm_num [sub_eq_add_neg]

private theorem odd_of_prime_mem {A : Set ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    {p : ℕ} (hp : p ∈ oddPrimes A) : Odd p := by
  exact (hA p hp.1).odd_of_ne_two (by simpa only [Set.mem_singleton_iff] using hp.2)

theorem summable_primeU_odd {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (quadraticU k ε (p : ℕ) : ℝ) else 0) := by
  have hβ := one_lt_quadraticBeta hp
  have hs : Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then
      (if ε = -1 then
        (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) + (quadraticBeta k ε ^ (p : ℕ))⁻¹)
      else (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) - (quadraticBeta k ε ^ (p : ℕ))⁻¹))
      else 0) := by
    by_cases he : ε = -1
    · simpa only [if_pos he] using summable_primePlusKernelSeries hβ A
    · simpa only [if_neg he] using summable_primeMinusSeries hβ A
  apply (hs.mul_left (Real.sqrt (quadraticDiscriminant k ε))).congr
  intro p
  by_cases hpA : (p : ℕ) ∈ oddPrimes A
  · simp only [if_pos hpA]
    exact (quadraticU_odd_reciprocal hp (odd_of_prime_mem hA hpA)).symm
  · simp [hpA]

theorem summable_primeV_odd {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (quadraticV k ε (p : ℕ) : ℝ) else 0) := by
  have hβ := one_lt_quadraticBeta hp
  have hs : Summable (fun p : ℕ+ => if (p : ℕ) ∈ oddPrimes A then
      (if ε = -1 then
        (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) - (quadraticBeta k ε ^ (p : ℕ))⁻¹)
      else (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) + (quadraticBeta k ε ^ (p : ℕ))⁻¹))
      else 0) := by
    by_cases he : ε = -1
    · simpa only [if_pos he] using summable_primeMinusSeries hβ A
    · simpa only [if_neg he] using summable_primePlusKernelSeries hβ A
  apply hs.congr
  intro p
  by_cases hpA : (p : ℕ) ∈ oddPrimes A
  · simp only [if_pos hpA]
    exact (quadraticV_odd_reciprocal hp (odd_of_prime_mem hA hpA)).symm
  · simp [hpA]

theorem summable_primeUSeries {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ A then
      (1 : ℝ) / (quadraticU k ε (p : ℕ) : ℝ) else 0) :=
  summable_indicator_of_remove_two A _ (summable_primeU_odd hp A hA)

theorem summable_primeVSeries {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun p : ℕ+ => if (p : ℕ) ∈ A then
      (1 : ℝ) / (quadraticV k ε (p : ℕ) : ℝ) else 0) :=
  summable_indicator_of_remove_two A _ (summable_primeV_odd hp A hA)

theorem tsum_primeU_odd {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    (∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (quadraticU k ε (p : ℕ) : ℝ) else 0) =
      Real.sqrt (quadraticDiscriminant k ε) *
        (if ε = -1 then primePlusKernelSeries (quadraticBeta k ε) A
        else primeMinusSeries (quadraticBeta k ε) A) := by
  calc
    _ = ∑' p : ℕ+, Real.sqrt (quadraticDiscriminant k ε) *
        (if (p : ℕ) ∈ oddPrimes A then
          (if ε = -1 then
            (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) + (quadraticBeta k ε ^ (p : ℕ))⁻¹)
          else (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) - (quadraticBeta k ε ^ (p : ℕ))⁻¹))
        else 0) := by
      apply tsum_congr
      intro p
      by_cases hpA : (p : ℕ) ∈ oddPrimes A
      · simp only [if_pos hpA]
        exact quadraticU_odd_reciprocal hp (odd_of_prime_mem hA hpA)
      · simp [hpA]
    _ = _ := by
      rw [tsum_mul_left]
      by_cases he : ε = -1 <;> simp only [he, if_pos, if_false, primePlusKernelSeries,
        primeMinusSeries]

theorem tsum_primeV_odd {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    (∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
      (1 : ℝ) / (quadraticV k ε (p : ℕ) : ℝ) else 0) =
      (if ε = -1 then primeMinusSeries (quadraticBeta k ε) A
      else primePlusKernelSeries (quadraticBeta k ε) A) := by
  calc
    _ = ∑' p : ℕ+, if (p : ℕ) ∈ oddPrimes A then
          (if ε = -1 then
            (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) - (quadraticBeta k ε ^ (p : ℕ))⁻¹)
          else (1 : ℝ) / (quadraticBeta k ε ^ (p : ℕ) + (quadraticBeta k ε ^ (p : ℕ))⁻¹))
        else 0 := by
      apply tsum_congr
      intro p
      by_cases hpA : (p : ℕ) ∈ oddPrimes A
      · simp only [if_pos hpA]
        exact quadraticV_odd_reciprocal hp (odd_of_prime_mem hA hpA)
      · simp [hpA]
    _ = _ := by
      by_cases he : ε = -1 <;> simp only [he, if_pos, if_false, primePlusKernelSeries,
        primeMinusSeries]

theorem primeUSeries_eq_binet {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeUSeries k ε A = Real.sqrt (quadraticDiscriminant k ε) *
      (if ε = -1 then primePlusKernelSeries (quadraticBeta k ε) A
      else primeMinusSeries (quadraticBeta k ε) A) + (primeUTwoTerm k A : ℝ) := by
  unfold primeUSeries
  rw [tsum_indicator_remove_two A _ (summable_primeU_odd hp A hA),
    tsum_primeU_odd hp A hA]
  by_cases h2 : 2 ∈ A <;> simp [primeUTwoTerm, h2, PNat.val_ofNat, quadraticU_two, one_div]

theorem primeVSeries_eq_binet {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeVSeries k ε A =
      (if ε = -1 then primeMinusSeries (quadraticBeta k ε) A
      else primePlusKernelSeries (quadraticBeta k ε) A) + (primeVTwoTerm k ε A : ℝ) := by
  unfold primeVSeries
  rw [tsum_indicator_remove_two A _ (summable_primeV_odd hp A hA),
    tsum_primeV_odd hp A hA]
  by_cases h2 : 2 ∈ A <;> simp [primeVTwoTerm, h2, PNat.val_ofNat, quadraticV_two, one_div]

theorem primeUSeries_negative {k : ℤ} (hk : 1 ≤ k)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeUSeries k (-1) A = Real.sqrt (quadraticDiscriminant k (-1)) *
      primePlusKernelSeries (quadraticBeta k (-1)) A + (primeUTwoTerm k A : ℝ) := by
  simpa using primeUSeries_eq_binet (Or.inl ⟨rfl, hk⟩) A hA

theorem primeUSeries_positive {k : ℤ} (hk : 3 ≤ k)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeUSeries k 1 A = Real.sqrt (quadraticDiscriminant k 1) *
      primeMinusSeries (quadraticBeta k 1) A + (primeUTwoTerm k A : ℝ) := by
  simpa using primeUSeries_eq_binet (Or.inr ⟨rfl, hk⟩) A hA

theorem primeVSeries_negative {k : ℤ} (hk : 1 ≤ k)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeVSeries k (-1) A = primeMinusSeries (quadraticBeta k (-1)) A +
      (primeVTwoTerm k (-1) A : ℝ) := by
  simpa using primeVSeries_eq_binet (Or.inl ⟨rfl, hk⟩) A hA

theorem primeVSeries_positive {k : ℤ} (hk : 3 ≤ k)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    primeVSeries k 1 A = primePlusKernelSeries (quadraticBeta k 1) A +
      (primeVTwoTerm k 1 A : ℝ) := by
  simpa using primeVSeries_eq_binet (Or.inr ⟨rfl, hk⟩) A hA

theorem summable_norm_primeUSeries {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun p : ℕ+ => ‖if (p : ℕ) ∈ A then
      (1 : ℝ) / (quadraticU k ε (p : ℕ) : ℝ) else 0‖) :=
  (summable_primeUSeries hp A hA).norm

theorem summable_norm_primeVSeries {k ε : ℤ} (hp : QuadraticParameters k ε)
    (A : Set ℕ) (hA : ∀ p ∈ A, Nat.Prime p) :
    Summable (fun p : ℕ+ => ‖if (p : ℕ) ∈ A then
      (1 : ℝ) / (quadraticV k ε (p : ℕ) : ℝ) else 0‖) :=
  (summable_primeVSeries hp A hA).norm

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.primeUSeries_eq_binet
#print axioms LambertDigits.Pisot.Twist.primeVSeries_eq_binet
#print axioms LambertDigits.Pisot.Twist.primeUSeries_negative
#print axioms LambertDigits.Pisot.Twist.primeUSeries_positive
#print axioms LambertDigits.Pisot.Twist.primeVSeries_negative
#print axioms LambertDigits.Pisot.Twist.primeVSeries_positive
#print axioms LambertDigits.Pisot.Twist.summable_norm_primeUSeries
#print axioms LambertDigits.Pisot.Twist.summable_norm_primeVSeries
