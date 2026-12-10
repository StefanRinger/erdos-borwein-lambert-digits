import LambertDigits.Arithmetic.Model.ModelData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! # Elementary entropy estimates for the arithmetic transfer

The Gibbs inequality and entropy of a finitely supported remainder
variable are elementary auxiliary facts here.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

theorem klSummand_ge_sub (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hac : p ≠ 0 → q ≠ 0) :
    p - q ≤ if p = 0 then 0 else p * Real.log (p / q) := by
  by_cases hp0 : p = 0
  · simp only [hp0, if_true, zero_sub]
    exact neg_nonpos.mpr hq
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq0 : q ≠ 0 := hac hp0
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  have hl := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  have hm := mul_le_mul_of_nonneg_left hl hp
  have heq : Real.log (q / p) = -Real.log (p / q) := by
    rw [Real.log_div hq0 hp0, Real.log_div hp0 hq0]
    ring
  have hdiv : p * (q / p - 1) = q - p := by
    field_simp
  rw [heq, hdiv] at hm
  simp only [hp0, if_false]
  linarith

theorem finiteKL_nonneg {A : Type} [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hps : ∑ a, p a = 1) (hqs : ∑ a, q a = 1)
    (hac : ∀ a, p a ≠ 0 → q a ≠ 0) :
    0 ≤ ∑ a, if p a = 0 then 0 else p a * Real.log (p a / q a) := by
  have h := sum_le_sum (s := (univ : Finset A)) fun a _ =>
    klSummand_ge_sub (p a) (q a) (hp a) (hq a) (hac a)
  simpa only [sum_sub_distrib, hps, hqs, sub_self] using h

namespace ReadField

variable {S : Type} [Fintype S] {J k : ℕ}

theorem q_sum_univ (F : ReadField S J k) (s : S) (i : Fin k) :
    ∑ z, F.q s i z = 1 := by
  calc
    (∑ z, F.q s i z) = ∑ z ∈ F.admissible s i, F.q s i z := by
      symm
      exact sum_subset (subset_univ _) fun z _ hz => F.qAdmissible s i z hz
    _ = 1 := F.q_sum s i

theorem product_reference_sum (F : ReadField S J k) (s : S) :
    ∑ x, F.productReference s x = 1 := by
  unfold productReference
  rw [← Fintype.prod_sum]
  simp only [F.q_sum_univ, prod_const_one]

theorem KL_nonneg (F : ReadField S J k) (s : S) : 0 ≤ F.KL s := by
  apply finiteKL_nonneg (F.P s) (F.productReference s)
  · exact F.P_nonneg s
  · intro x
    exact prod_nonneg fun i _ => F.q_nonneg s i (x i)
  · exact F.P_sum s
  · exact F.product_reference_sum s
  · intro x hx
    exact Finset.prod_ne_zero_iff.mpr fun i _ => F.P_ll_q s x hx i

theorem Kbar_nonneg (F : ReadField S J k) : 0 ≤ F.Kbar := by
  exact sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s) (F.KL_nonneg s)

end ReadField

namespace DiscreteDistribution

theorem sum_range_mass (p : DiscreteDistribution ℕ) (w : ℕ)
    (hs : ∀ j, w < j → p.mass j = 0) :
    ∑ j ∈ range (w + 1), p.mass j = 1 := by
  have hf : HasSum p.mass (∑ j ∈ range (w + 1), p.mass j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => hs j (by simpa using hj)
  exact hf.unique p.sum

theorem entropy_has_finite_support (p : DiscreteDistribution ℕ) (w : ℕ)
    (hs : ∀ j, w < j → p.mass j = 0) :
    HasSum (fun j => -p.mass j * Real.log (p.mass j))
      (∑ j ∈ range (w + 1), -p.mass j * Real.log (p.mass j)) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [hs j (by simpa using hj)]
  simp

theorem entropy_le_log (p : DiscreteDistribution ℕ) (w : ℕ)
    (hs : ∀ j, w < j → p.mass j = 0) :
    discreteEntropy p ≤ Real.log (w + 1) := by
  have hK : 0 < (w : ℝ) + 1 := by positivity
  have hq : 0 < 1 / ((w : ℝ) + 1) := by positivity
  have hloc (j : ℕ) : -p.mass j * Real.log (p.mass j) ≤
      p.mass j * Real.log (w + 1) - p.mass j + 1 / (w + 1) := by
    have h := klSummand_ge_sub (p.mass j) (1 / (w + 1))
      (p.nonneg j) hq.le (fun _ => hq.ne')
    by_cases hj : p.mass j = 0
    · simp only [hj, neg_zero, zero_mul, sub_zero, zero_add]
      exact hq.le
    · have hlog : Real.log (p.mass j / (1 / (w + 1))) =
          Real.log (p.mass j) + Real.log (w + 1) := by
        rw [show p.mass j / (1 / (w + 1)) = p.mass j * (w + 1) by field_simp,
          Real.log_mul hj hK.ne']
      simp only [hj, if_false, hlog] at h
      nlinarith
  have ht := sum_le_sum (s := range (w + 1)) fun j _ => hloc j
  have hqsum : (∑ _j ∈ range (w + 1), 1 / ((w : ℝ) + 1)) = 1 := by
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have hp := p.sum_range_mass w hs
  have heq := (p.entropy_has_finite_support w hs).tsum_eq
  unfold discreteEntropy
  rw [heq]
  simpa only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hp, one_mul,
    hqsum, sub_add_cancel] using ht

theorem entropy_dirac_zero (p : DiscreteDistribution ℕ)
    (hp : ∀ j, p.mass j = if j = 0 then 1 else 0) : discreteEntropy p = 0 := by
  unfold discreteEntropy
  have hzero : (fun j => -p.mass j * Real.log (p.mass j)) = (fun _ : ℕ => 0) := by
    funext j
    rw [hp j]
    split_ifs <;> simp
  rw [hzero, tsum_zero]

end DiscreteDistribution

/-- Only shifts actually read pay remainder entropy. -/
theorem entropy_sum_le_read {S : Type} [Fintype S] {k : ℕ}
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (W : S → Fin k → DiscreteDistribution ℕ) (read : S → Fin k → Prop)
    (w : ℕ)
    (htraeger : ∀ s i j, w < j → (W s i).mass j = 0)
    (hnull : ∀ s i, ¬read s i → ∀ j,
      (W s i).mass j = if j = 0 then 1 else 0) :
    (∑ s, π s * ∑ i, discreteEntropy (W s i)) ≤
      (∑ s, π s * ((univ.filter (read s)).card : ℝ)) * Real.log (w + 1) := by
  have hsite (s : S) (i : Fin k) : discreteEntropy (W s i) ≤
      if read s i then Real.log (w + 1) else 0 := by
    by_cases hi : read s i
    · simp only [hi, if_true]
      exact (W s i).entropy_le_log w (htraeger s i)
    · simp only [hi, if_false]
      exact le_of_eq ((W s i).entropy_dirac_zero (hnull s i hi))
  calc
    _ ≤ ∑ s, π s * ∑ i, if read s i then Real.log (w + 1) else 0 := by
      apply sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsite s i) (hπ s)
    _ = ∑ s, π s * (((univ.filter (read s)).card : ℝ) * Real.log (w + 1)) := by
      apply sum_congr rfl
      intro s _
      congr 1
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
    _ = _ := by simp only [← mul_assoc, ← sum_mul]

#print axioms ReadField.Kbar_nonneg
#print axioms DiscreteDistribution.entropy_le_log

end LambertDigits.Arithmetic.Model
