import LambertDigits.Probability.Entropy

/-! # Deterministic complex estimates for Lemma / F6

The product error is telescoped directly. Thus neither an unstopped
quotient nor a complex logarithm is needed. The constants agree with
the finite endpoint product in the paper.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

theorem norm_one_add_le_exp_norm (z : ℂ) : ‖1 + z‖ ≤ Real.exp ‖z‖ := by
  have h := norm_add_le (1 : ℂ) z
  simp only [norm_one] at h
  exact h.trans (by simpa only [add_comm] using Real.add_one_le_exp ‖z‖)

/-- A norm bound for a finite product without a smallness assumption. -/
theorem norm_prod_one_add_le_exp_sum {ι : Type*} (T : Finset ι) (u : ι → ℂ) :
    ‖∏ i ∈ T, (1 + u i)‖ ≤ Real.exp (∑ i ∈ T, ‖u i‖) := by
  rw [Complex.norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact norm_nonneg _
  · intro i _
    exact norm_one_add_le_exp_norm _

theorem norm_exp_sum_le_exp_sum_norm {ι : Type*} (T : Finset ι) (u : ι → ℂ) :
    ‖Complex.exp (∑ i ∈ T, u i)‖ ≤ Real.exp (∑ i ∈ T, ‖u i‖) := by
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (norm_sum_le T u))

theorem one_add_ne_zero_of_norm_le_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 + z ≠ 0 := by
  have htri := norm_add_le (1 + z) (-z)
  have he : (1 + z) + -z = (1 : ℂ) := by ring
  rw [he, norm_one, norm_neg] at htri
  have hn : 0 < ‖1 + z‖ := by linarith
  exact norm_pos_iff.mp hn

/-- The inverse-factor bound on a retained step of the stopped product.
The assumption also guarantees a nonzero denominator. -/
theorem norm_inv_one_add_le_exp {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 + z)⁻¹‖ ≤ Real.exp (2 * ‖z‖) := by
  have hden : 0 < 1 - ‖z‖ := by linarith
  have htri := norm_add_le (1 + z) (-z)
  have he : (1 + z) + -z = (1 : ℂ) := by ring
  rw [he, norm_one, norm_neg] at htri
  have hlow : 1 - ‖z‖ ≤ ‖1 + z‖ := by linarith
  have hlog : Real.log ((1 - ‖z‖)⁻¹) ≤ 2 * ‖z‖ := by
    rw [Real.log_inv]
    have hh := neg_log_one_sub_le (norm_nonneg z) hz
    have hp := mul_nonneg (norm_nonneg z) (show 0 ≤ 1 / 2 - ‖z‖ by linarith)
    nlinarith
  calc
    ‖(1 + z)⁻¹‖ = 1 / ‖1 + z‖ := by simp only [norm_inv, one_div]
    _ ≤ 1 / (1 - ‖z‖) := one_div_le_one_div_of_le hden hlow
    _ ≤ Real.exp (2 * ‖z‖) := by
      have hh := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (inv_pos.mpr hden)] at hh
      simpa only [one_div] using hh

/-- A single Taylor remainder, in the direction convenient for product telescoping. -/
theorem norm_one_add_sub_exp_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 + z - Complex.exp z‖ ≤ ‖z‖ ^ 2 := by
  have he : 1 + z - Complex.exp z = -(Complex.exp z - 1 - z) := by ring
  rw [he, norm_neg]
  exact Complex.norm_exp_sub_one_sub_id_le hz

/-- The finite product Taylor error. The exponential factor contains only
the sum of norms; the error itself is the sum of squared norms. -/
theorem norm_prod_one_add_sub_exp_sum_le {ι : Type*}
    (T : Finset ι) (u : ι → ℂ) (hsmall : ∀ i ∈ T, ‖u i‖ ≤ 1) :
    ‖(∏ i ∈ T, (1 + u i)) - Complex.exp (∑ i ∈ T, u i)‖ ≤
      Real.exp (∑ i ∈ T, ‖u i‖) * (∑ i ∈ T, ‖u i‖ ^ 2) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hui : ‖u i‖ ≤ 1 := hsmall i (Finset.mem_insert_self _ _)
    have hT : ∀ j ∈ T, ‖u j‖ ≤ 1 := fun j hj => hsmall j (Finset.mem_insert_of_mem hj)
    have htail := ih hT
    have he : (1 + u i) * (∏ j ∈ T, (1 + u j)) -
        Complex.exp (u i) * Complex.exp (∑ j ∈ T, u j) =
        (1 + u i) * ((∏ j ∈ T, (1 + u j)) - Complex.exp (∑ j ∈ T, u j)) +
          (1 + u i - Complex.exp (u i)) * Complex.exp (∑ j ∈ T, u j) := by ring
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      Finset.sum_insert hi, Complex.exp_add, he]
    calc
      _ ≤ ‖(1 + u i) * ((∏ j ∈ T, (1 + u j)) - Complex.exp (∑ j ∈ T, u j))‖ +
          ‖(1 + u i - Complex.exp (u i)) * Complex.exp (∑ j ∈ T, u j)‖ := norm_add_le _ _
      _ = ‖1 + u i‖ * ‖(∏ j ∈ T, (1 + u j)) - Complex.exp (∑ j ∈ T, u j)‖ +
          ‖1 + u i - Complex.exp (u i)‖ * ‖Complex.exp (∑ j ∈ T, u j)‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ Real.exp ‖u i‖ * (Real.exp (∑ j ∈ T, ‖u j‖) * (∑ j ∈ T, ‖u j‖ ^ 2)) +
          ‖u i‖ ^ 2 * Real.exp (∑ j ∈ T, ‖u j‖) := by
        apply add_le_add
        · exact mul_le_mul (norm_one_add_le_exp_norm _) htail (norm_nonneg _) (Real.exp_pos _).le
        · exact mul_le_mul (norm_one_add_sub_exp_le_sq hui) (norm_exp_sum_le_exp_sum_norm T u)
            (norm_nonneg _) (sq_nonneg _)
      _ ≤ Real.exp (‖u i‖ + ∑ j ∈ T, ‖u j‖) *
          (‖u i‖ ^ 2 + ∑ j ∈ T, ‖u j‖ ^ 2) := by
        rw [Real.exp_add]
        have hexp : 1 ≤ Real.exp ‖u i‖ := by
          simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (norm_nonneg (u i))
        have hh := mul_nonneg
          (mul_nonneg (sq_nonneg ‖u i‖) (Real.exp_pos (∑ j ∈ T, ‖u j‖)).le)
          (sub_nonneg.mpr hexp)
        nlinarith

/-- An exponential difference bound for a norm-bounded difference. -/
theorem norm_exp_sub_exp_le {a b : ℂ} (hab : ‖a - b‖ ≤ 1) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 2 * Real.exp ‖b‖ * ‖a - b‖ := by
  have he : Complex.exp a = Complex.exp b * Complex.exp (a - b) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hd : Complex.exp a - Complex.exp b =
      Complex.exp b * (Complex.exp (a - b) - 1) := by rw [he]; ring
  rw [hd, norm_mul]
  calc
    _ ≤ Real.exp ‖b‖ * (2 * ‖a - b‖) :=
      mul_le_mul (Complex.norm_exp_le_exp_norm b) (Complex.norm_exp_sub_one_le hab)
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- A deterministic product adapter with exactly the capped error scale
required for F6. There is no additional assumption `‖1+u_i‖≤1`. -/
theorem endpoint_product_bound {ι : Type*}
    (T : Finset ι) (u : ι → ℂ) (b : ℂ) {K : ℝ} (hK : 1 ≤ K)
    (hsmall : ∀ i ∈ T, ‖u i‖ ≤ 1 / 2)
    (hsum : (∑ i ∈ T, ‖u i‖) ≤ K) :
    ‖(∏ i ∈ T, (1 + u i)) - Complex.exp b‖ ≤
      2 * Real.exp (K + ‖b‖) *
        min 1 (‖(∑ i ∈ T, u i) - b‖ + ∑ i ∈ T, ‖u i‖ ^ 2) := by
  let δ := ‖(∑ i ∈ T, u i) - b‖
  let q := ∑ i ∈ T, ‖u i‖ ^ 2
  have hδ : 0 ≤ δ := norm_nonneg _
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hK0 : 0 ≤ K := by linarith
  have hsmall1 : ∀ i ∈ T, ‖u i‖ ≤ 1 := fun i hi => (hsmall i hi).trans (by norm_num)
  have hprod : ‖∏ i ∈ T, (1 + u i)‖ ≤ Real.exp K :=
    (norm_prod_one_add_le_exp_sum T u).trans (Real.exp_le_exp.mpr hsum)
  have hexpK : Real.exp K ≤ Real.exp (K + ‖b‖) :=
    Real.exp_le_exp.mpr (by linarith [norm_nonneg b])
  have hexpb : Real.exp ‖b‖ ≤ Real.exp (K + ‖b‖) :=
    Real.exp_le_exp.mpr (by linarith)
  change _ ≤ 2 * Real.exp (K + ‖b‖) * min 1 (δ + q)
  by_cases hε : δ + q ≤ 1
  · rw [min_eq_right hε]
    have hδ1 : ‖(∑ i ∈ T, u i) - b‖ ≤ 1 := by change δ ≤ 1; linarith
    have htail : ‖(∏ i ∈ T, (1 + u i)) - Complex.exp (∑ i ∈ T, u i)‖ ≤
        Real.exp K * q := by
      exact (norm_prod_one_add_sub_exp_sum_le T u hsmall1).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) hq)
    have hdiff : ‖Complex.exp (∑ i ∈ T, u i) - Complex.exp b‖ ≤
        2 * Real.exp ‖b‖ * δ := norm_exp_sub_exp_le hδ1
    have hcoef : Real.exp K ≤ 2 * Real.exp (K + ‖b‖) := by
      linarith [Real.exp_pos (K + ‖b‖)]
    calc
      _ = ‖((∏ i ∈ T, (1 + u i)) - Complex.exp (∑ i ∈ T, u i)) +
          (Complex.exp (∑ i ∈ T, u i) - Complex.exp b)‖ := by congr 1; ring
      _ ≤ ‖(∏ i ∈ T, (1 + u i)) - Complex.exp (∑ i ∈ T, u i)‖ +
          ‖Complex.exp (∑ i ∈ T, u i) - Complex.exp b‖ := norm_add_le _ _
      _ ≤ Real.exp K * q + 2 * Real.exp ‖b‖ * δ := add_le_add htail hdiff
      _ ≤ (2 * Real.exp (K + ‖b‖)) * q + (2 * Real.exp (K + ‖b‖)) * δ := by
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef hq)
          (mul_le_mul_of_nonneg_right (by linarith [hexpb]) hδ)
      _ = 2 * Real.exp (K + ‖b‖) * (δ + q) := by ring
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hε)), mul_one]
    calc
      _ ≤ ‖∏ i ∈ T, (1 + u i)‖ + ‖Complex.exp b‖ := norm_sub_le _ _
      _ ≤ Real.exp K + Real.exp ‖b‖ := add_le_add hprod (Complex.norm_exp_le_exp_norm b)
      _ ≤ 2 * Real.exp (K + ‖b‖) := by linarith

#print axioms norm_inv_one_add_le_exp
#print axioms norm_prod_one_add_sub_exp_sum_le
#print axioms endpoint_product_bound

end LambertDigits.Probability
