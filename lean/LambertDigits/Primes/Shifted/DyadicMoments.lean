import LambertDigits.Primes.Shifted.DivisorCounts
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Fractional moments from dyadic level bounds

A vanishing bound for nonempty levels is combined with a uniform power
tail. The resulting summable geometric majorant proves convergence of
the whole fractional moment without exchanging unbounded cutoffs.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Primes.Shifted

/-- `lem:rate-to-moment`: the explicit summable control
built from a small-event bound and a uniform power tail.
-/
def dyadicMoment (α γ A B : ℝ) : ℝ :=
  ∑' j : ℕ, ((2 : ℝ) ^ α) ^ (j+1) * min A (B * ((2 : ℝ) ^ (-γ)) ^ j)

/-- `lem:rate-to-moment`: the dyadic majorant is geometric.
-/
theorem dyadic_weight_product (α γ B : ℝ) (j : ℕ) :
    ((2 : ℝ) ^ α) ^ (j+1) * (B * ((2 : ℝ) ^ (-γ)) ^ j) =
      (B * (2 : ℝ) ^ α) * ((2 : ℝ) ^ (α-γ)) ^ j := by
  rw [pow_succ]
  have hr : (2 : ℝ) ^ (α-γ) = (2 : ℝ) ^ α * (2 : ℝ) ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
  rw [hr, mul_pow]
  ring

/-- `lem:rate-to-moment`: a strictly smaller moment
exponent gives a summable dyadic dominating series.
-/
theorem summable_dyadic_dominant {α γ : ℝ} (hαγ : α < γ) (B : ℝ) :
    Summable (fun j : ℕ =>
      ((2 : ℝ) ^ α) ^ (j+1) * (B * ((2 : ℝ) ^ (-γ)) ^ j)) := by
  simp_rw [dyadic_weight_product]
  apply (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    (show (2 : ℝ) ^ (α-γ) < 1 from by
      simpa only [Real.rpow_zero] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (show α-γ < 0 by linarith))).mul_left

/-- `lem:rate-to-moment`: the explicit minimum majorant
is summable whenever both probability bounds are nonnegative.
-/
theorem summable_dyadic_min {α γ A B : ℝ} (hαγ : α < γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable (fun j : ℕ =>
      ((2 : ℝ) ^ α) ^ (j+1) * min A (B * ((2 : ℝ) ^ (-γ)) ^ j)) := by
  apply (summable_dyadic_dominant hαγ B).of_nonneg_of_le
  · intro j
    positivity
  · intro j
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)

/-- `lem:rate-to-moment`: the control sequence is nonnegative.
-/
theorem dyadicMoment_nonneg {α γ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ dyadicMoment α γ A B := by
  apply tsum_nonneg
  intro j
  positivity

/-- `lem:rate-to-moment`: as the small-event bound tends
to zero, the entire dyadic moment control tends to zero.
-/
theorem dyadicMoment_tendsto_zero {α γ B : ℝ} (hαγ : α < γ)
    (hB : 0 ≤ B) {A : ℕ → ℝ} (hA : ∀ R, 0 ≤ A R)
    (ht : Tendsto A atTop (𝓝 0)) :
    Tendsto (fun R => dyadicMoment α γ (A R) B) atTop (𝓝 0) := by
  have hlim (j : ℕ) : Tendsto
      (fun R => ((2 : ℝ) ^ α) ^ (j+1) *
        min (A R) (B * ((2 : ℝ) ^ (-γ)) ^ j)) atTop (𝓝 0) := by
    have h := (ht.min (tendsto_const_nhds (x := B * ((2 : ℝ) ^ (-γ)) ^ j))).const_mul
      (((2 : ℝ) ^ α) ^ (j+1))
    simpa only [min_eq_left (show 0 ≤ B * ((2 : ℝ) ^ (-γ)) ^ j by positivity),
      mul_zero] using h
  have h := tendsto_tsum_of_dominated_convergence
    (summable_dyadic_dominant hαγ B) hlim
    (Eventually.of_forall (fun R j => by
      have hAR := hA R
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
  simpa only [dyadicMoment, tsum_zero] using h

/-- `lem:rate-to-moment`: each fixed natural value has
only finitely many nonempty dyadic levels.
-/
theorem summable_dyadic_levels (α : ℝ) (k : ℕ) :
    Summable (fun j : ℕ =>
      if 2^j ≤ k then ((2 : ℝ) ^ α) ^ (j+1) else 0) := by
  apply summable_of_hasFiniteSupport
  apply (range (k+1)).finite_toSet.subset
  intro j hj
  apply mem_range.mpr
  by_contra h
  have hpow : ¬ 2^j ≤ k := by
    have hjp := j.lt_two_pow_self
    omega
  simp [Function.mem_support, hpow] at hj

/-- `lem:rate-to-moment`: one containing dyadic level
already bounds the fractional power of a natural value.
-/
theorem rpow_le_dyadic_levels {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (k : ℝ) ^ α ≤ ∑' j : ℕ,
      if 2^j ≤ k then ((2 : ℝ) ^ α) ^ (j+1) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, Real.zero_rpow hα.ne']
    apply tsum_nonneg
    intro j
    split_ifs <;> positivity
  let j := Nat.log 2 k
  have hl : 2^j ≤ k := Nat.pow_log_le_self 2 hk
  have hu : k < 2^(j+1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hpow : (k : ℝ) ^ α ≤ ((2 : ℝ) ^ α) ^ (j+1) := by
    calc
      _ ≤ ((2 : ℝ) ^ (j+1)) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hu.le) hα.le
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm,
          Real.rpow_mul_natCast (by norm_num)]
  have hs := (summable_dyadic_levels α k).le_tsum j
    (fun i hi => by split_ifs <;> positivity)
  rw [if_pos hl] at hs
  exact hpow.trans hs

/-- `lem:rate-to-moment`: finite fractional moments are
bounded by the explicit minimum of the two uniform level estimates.
-/
theorem finite_rpow_le_dyadicMoment {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {α γ A B N : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hsmall : ∀ j : ℕ, ((s.filter (fun n => 2^j ≤ f n)).card : ℝ) ≤ A*N)
    (hpower : ∀ j : ℕ, ((s.filter (fun n => 2^j ≤ f n)).card : ℝ) ≤
      B*N*((2 : ℝ)^(-γ))^j) :
    (∑ n ∈ s, (f n : ℝ)^α) ≤ dyadicMoment α γ A B * N := by
  let F : ℕ → ι → ℝ := fun j n =>
    if 2^j ≤ f n then ((2 : ℝ)^α)^(j+1) else 0
  have hs (n : ι) (_hn : n ∈ s) : Summable (fun j => F j n) :=
    summable_dyadic_levels α (f n)
  have heq (j : ℕ) : (∑ n ∈ s, F j n) =
      ((2 : ℝ)^α)^(j+1) * ((s.filter (fun n => 2^j ≤ f n)).card : ℝ) := by
    dsimp [F]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  have hsum : Summable (fun j =>
      ((2 : ℝ)^α)^(j+1) * ((s.filter (fun n => 2^j ≤ f n)).card : ℝ)) :=
    (summable_sum hs).congr heq
  have hterm (j : ℕ) :
      ((2 : ℝ)^α)^(j+1) * ((s.filter (fun n => 2^j ≤ f n)).card : ℝ) ≤
        (((2 : ℝ)^α)^(j+1) * min A (B*((2 : ℝ)^(-γ))^j)) * N := by
    have hb : ((s.filter (fun n => 2^j ≤ f n)).card : ℝ) ≤
        min A (B*((2 : ℝ)^(-γ))^j) * N := by
      rw [min_mul_of_nonneg _ _ hN]
      apply le_min (hsmall j)
      exact (hpower j).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ n ∈ s, ∑' j, F j n := sum_le_sum fun n hn => rpow_le_dyadic_levels hα (f n)
    _ = ∑' j, ∑ n ∈ s, F j n := (Summable.tsum_finsetSum hs).symm
    _ = ∑' j, ((2 : ℝ)^α)^(j+1) *
        ((s.filter (fun n => 2^j ≤ f n)).card : ℝ) := tsum_congr heq
    _ ≤ ∑' j, (((2 : ℝ)^α)^(j+1) * min A (B*((2 : ℝ)^(-γ))^j)) * N :=
      hsum.tsum_le_tsum hterm ((summable_dyadic_min hαγ hA hB).mul_right N)
    _ = _ := by rw [tsum_mul_right]; rfl

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.dyadic_weight_product
#print axioms LambertDigits.Primes.Shifted.summable_dyadic_dominant
#print axioms LambertDigits.Primes.Shifted.summable_dyadic_min
#print axioms LambertDigits.Primes.Shifted.dyadicMoment_nonneg
#print axioms LambertDigits.Primes.Shifted.dyadicMoment_tendsto_zero
#print axioms LambertDigits.Primes.Shifted.summable_dyadic_levels
#print axioms LambertDigits.Primes.Shifted.rpow_le_dyadic_levels
#print axioms LambertDigits.Primes.Shifted.finite_rpow_le_dyadicMoment
