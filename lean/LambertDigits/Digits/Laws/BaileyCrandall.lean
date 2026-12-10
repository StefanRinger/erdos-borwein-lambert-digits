import LambertDigits.Digits.Laws.NormalFourier
import LambertDigits.Digits.Foundation.BinaryObstruction.Series

/-! # The Bailey–Crandall sequence

Paper Corollary 3.18 (`cor:bailey-crandall`), in particular the exact
series identity and strict geometric perturbation. No arithmetic
theorem is imported for these identities.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable def baileyCrandallValue (d : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 d, ((2 : ℝ)^d - 1) / ((2 : ℝ)^k - 1)

noncomputable def baileyCrandall (d : ℕ) : ℝ := Int.fract (baileyCrandallValue d)

noncomputable def bcRemainder (d : ℕ) : ℝ :=
  ∑' r : ℕ, (1 : ℝ) / ((2 : ℝ)^(d+r+1) - 1)

noncomputable def bcError (d : ℕ) : ℝ :=
  1 - ((2 : ℝ)^d - 1) * bcRemainder d

private theorem sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (d : ℕ) :
    (∑ k ∈ Icc 1 d, f k) = ∑ k ∈ range d, f (k+1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

private theorem eb_summable_succ :
    Summable (fun n : ℕ => (1 : ℝ) / ((2 : ℝ)^(n+1) - 1)) := by
  exact (summable_pnat_iff_summable_succ
    (f := fun n : ℕ => (1 : ℝ)/((2 : ℝ)^n-1))).mp
    (LambertDigits.Digits.Foundation.BinaryObstruction.summable_erdosBorwein_terms (B := 2) (by decide))

theorem bcRemainder_summable (d : ℕ) :
    Summable (fun r : ℕ => (1 : ℝ) / ((2 : ℝ)^(d+r+1) - 1)) := by
  have hh := (summable_nat_add_iff d).mpr eb_summable_succ
  simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hh

theorem eb_eq_partial_add_bcRemainder (d : ℕ) :
    LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 =
      (∑ k ∈ Icc 1 d, (1 : ℝ) / ((2 : ℝ)^k - 1)) + bcRemainder d := by
  calc
    _ = ∑' n : ℕ, (1 : ℝ) / ((2 : ℝ)^(n+1) - 1) := by
      exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (1 : ℝ)/((2 : ℝ)^n-1))
    _ = (∑ n ∈ range d, (1 : ℝ) / ((2 : ℝ)^(n+1) - 1)) +
        ∑' r : ℕ, (1 : ℝ) / ((2 : ℝ)^(r+d+1) - 1) :=
      (eb_summable_succ.sum_add_tsum_nat_add d).symm
    _ = _ := by
      rw [sum_Icc_one_eq_sum_range_succ]
      simp only [bcRemainder, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- The exact real identity before reduction modulo one. -/
theorem baileyCrandallValue_eq (d : ℕ) :
    baileyCrandallValue d =
      (2 : ℝ)^d * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 -
        LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 - 1 + bcError d := by
  have he := eb_eq_partial_add_bcRemainder d
  have hs : baileyCrandallValue d = ((2 : ℝ)^d - 1) *
      (∑ k ∈ Icc 1 d, (1 : ℝ) / ((2 : ℝ)^k - 1)) := by
    simp only [baileyCrandallValue, Finset.mul_sum, mul_one_div]
  rw [hs, bcError, he]
  ring

/-- The exact Bailey–Crandall identity with the paper error `t_d`. -/
theorem baileyCrandall_eq_fract (d : ℕ) :
    baileyCrandall d = Int.fract
      ((2 : ℝ)^d * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 -
        LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 - 1 + bcError d) := by
  rw [baileyCrandall, baileyCrandallValue_eq]

private theorem bc_scaled_term_bounds {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    (1 - 1/(2 : ℝ)^d) / (2 : ℝ)^(r+1) <
      ((2 : ℝ)^d-1) / ((2 : ℝ)^(d+r+1)-1) ∧
    ((2 : ℝ)^d-1) / ((2 : ℝ)^(d+r+1)-1) < 1/(2 : ℝ)^(r+1) := by
  let A : ℝ := (2 : ℝ)^d
  let B : ℝ := (2 : ℝ)^(r+1)
  have hA : 1 < A := one_lt_pow₀ (by norm_num) (by omega)
  have hB : 1 < B := one_lt_pow₀ (by norm_num) (by omega)
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hden : 0 < A*B-1 := by nlinarith
  have hp : (2 : ℝ)^(d+r+1) = A*B := by
    dsimp [A, B]
    rw [Nat.add_assoc, pow_add]
  rw [hp]
  change (1-1/A)/B < (A-1)/(A*B-1) ∧ (A-1)/(A*B-1) < 1/B
  constructor
  · have heq : (1-1/A)/B = (A-1)/(A*B) := by
      field_simp
    rw [heq]
    apply (div_lt_div_iff₀ (mul_pos hA0 hB0) hden).mpr
    nlinarith
  · apply (div_lt_div_iff₀ hden hB0).mpr
    nlinarith

private theorem bc_geometric_hasSum :
    HasSum (fun r : ℕ => (1 : ℝ)/(2 : ℝ)^(r+1)) 1 := by
  simpa only [pow_succ, div_div, mul_comm] using hasSum_geometric_two' (1 : ℝ)

/-- The paper error satisfies the strict bounds, including d=1. -/
theorem bcError_bounds {d : ℕ} (hd : 1 ≤ d) :
    0 < bcError d ∧ bcError d < 1/(2 : ℝ)^d := by
  have hs : Summable (fun r : ℕ => ((2 : ℝ)^d-1) / ((2 : ℝ)^(d+r+1)-1)) := by
    simpa only [mul_one_div] using (bcRemainder_summable d).mul_left ((2 : ℝ)^d-1)
  have hgs : HasSum (fun r : ℕ => (1-1/(2 : ℝ)^d)/(2 : ℝ)^(r+1))
      (1-1/(2 : ℝ)^d) := by
    simpa only [mul_one_div, mul_one] using bc_geometric_hasSum.mul_left (1-1/(2 : ℝ)^d)
  have hsum : (∑' r : ℕ, ((2 : ℝ)^d-1) / ((2 : ℝ)^(d+r+1)-1)) =
      ((2 : ℝ)^d-1) * bcRemainder d := by
    simp only [bcRemainder, div_eq_mul_inv, one_mul, tsum_mul_left]
  have hlo := Summable.tsum_lt_tsum (i := 0) (fun r => (bc_scaled_term_bounds hd r).1.le)
    (bc_scaled_term_bounds hd 0).1 hgs.summable hs
  have hhi := Summable.tsum_lt_tsum (i := 0) (fun r => (bc_scaled_term_bounds hd r).2.le)
    (bc_scaled_term_bounds hd 0).2 hs bc_geometric_hasSum.summable
  rw [hgs.tsum_eq, hsum] at hlo
  rw [hsum, bc_geometric_hasSum.tsum_eq] at hhi
  unfold bcError
  constructor <;> linarith

end LambertDigits.Digits.Laws
