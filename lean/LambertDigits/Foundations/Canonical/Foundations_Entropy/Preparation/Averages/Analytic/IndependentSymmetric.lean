import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.FiniteModel
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.SymmetricBounds

/-! # Symmetric moments in the independent residue model

The remainder in each band of Lemma is an elementary symmetric sum of local
norms. Finite product expectations turn it into the symmetric sum of local means.
-/

open Finset

namespace LambertDigits.Averages

/-- Constants have their usual expectation on a nonempty finite type.
-/
theorem uniformMean_const {α R : Type*} [Fintype α] [Nonempty α] [Field R] [CharZero R]
    (c : R) : uniformMean (fun _ : α => c) = c := by
  have hc : (Fintype.card α : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniformMean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Uniform finite expectations commute with finite sums.
-/
theorem uniformMean_sum {α ι R : Type*} [Fintype α] [Field R]
    (s : Finset ι) (f : ι → α → R) :
    uniformMean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, uniformMean (f i) := by
  simp only [uniformMean]
  rw [sum_comm, sum_div]

/-- A nonnegative observable has nonnegative uniform mean.
-/
theorem uniformMean_nonneg {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ uniformMean f :=
  div_nonneg (sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

open Classical in
/-- Independence also factors products over a subset of the coordinates.
-/
theorem uniformMean_pi_prod_subset {ι R : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] [Field R] [CharZero R]
    (s : Finset ι) (f : ∀ i, κ i → R) :
    uniformMean (fun x : ∀ i, κ i => ∏ i ∈ s, f i (x i)) =
      ∏ i ∈ s, uniformMean (f i) := by
  have heq (i : ι) : uniformMean (fun x => if i ∈ s then f i x else 1) =
      if i ∈ s then uniformMean (f i) else 1 := by
    by_cases hi : i ∈ s <;> simp [hi, uniformMean_const]
  simpa only [heq, prod_ite_mem_eq] using
    uniformMean_pi_prod (fun i x => if i ∈ s then f i x else 1)

open Classical in
/-- Elementary symmetric moments factor under the independent model.
-/
theorem uniformMean_pi_elementarySymmetric {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (s : Finset ι) (f : ∀ i, κ i → ℝ) (m : ℕ) :
    uniformMean (fun x : ∀ i, κ i => elementarySymmetric s (fun i => f i (x i)) m) =
      elementarySymmetric s (fun i => uniformMean (f i)) m := by
  unfold elementarySymmetric
  rw [uniformMean_sum]
  exact sum_congr rfl fun t _ => uniformMean_pi_prod_subset t f

open Classical in
/-- The expected symmetric remainder of a prime band is at most `4⁻ᵐ`, using
only its reciprocal mass and the common local budget.
-/
theorem uniformMean_band_remainder_le {ι : Type*} [Fintype ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] (f : ∀ i, ZMod (q i) → ℂ) (G B₀ : ℝ) (m : ℕ)
    (hG : 0 ≤ G) (hbudget : ∀ i, ∑ v, ‖f i v‖ ≤ G)
    (hmass : (∑ i, (1 : ℝ) / q i) ≤ B₀)
    (hm : 4 * Real.exp 1 * (G * B₀) ≤ m) :
    uniformMean (fun x : ∀ i, ZMod (q i) =>
      elementarySymmetric univ (fun i => ‖f i (x i)‖) m) ≤ (4 : ℝ)⁻¹ ^ m := by
  rw [uniformMean_pi_elementarySymmetric univ (fun i v => ‖f i v‖) m]
  have hmean : (∑ i, uniformMean (fun v => ‖f i v‖)) ≤ G * B₀ := by
    calc
      (∑ i, uniformMean (fun v => ‖f i v‖)) ≤ ∑ i, G / (q i : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [uniformMean, ZMod.card]
        exact div_le_div_of_nonneg_right (hbudget i) (Nat.cast_nonneg _)
      _ = G * ∑ i, (1 : ℝ) / q i := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ ≤ G * B₀ := mul_le_mul_of_nonneg_left hmass hG
  apply elementarySymmetric_le_four_inv_pow univ _ m
  · intro i _
    exact uniformMean_nonneg _ (fun _ => norm_nonneg _)
  · exact (mul_le_mul_of_nonneg_left hmean (by positivity)).trans hm

end LambertDigits.Averages
