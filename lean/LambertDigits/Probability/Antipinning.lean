import LambertDigits.Probability.CountingProcess
import LambertDigits.Probability.Entropy

/-! Lemma: antipinning on the actual conditional site rows.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

theorem w_nonneg (s : S) (i : Fin k) (x : path J k) (z : targetList J) :
    0 ≤ F.w s i x z :=
  conditional_row_nonneg (F.P_nonneg s) (F.q_nonneg s) i x z

theorem w_sum (s : S) (i : Fin k) (x : path J k) : ∑ z, F.w s i x z = 1 :=
  sum_conditional_row (F.q_assembly s) i x

theorem w_ll_q (s : S) (i : Fin k) (x : path J k) :
    absoluteContinuous (F.w s i x) (F.q s i) :=
  conditional_row_absolute_continuous (F.P_ll_q s) i x

theorem w_admissible (s : S) (i : Fin k) (x : path J k) (z : targetList J)
    (hz : z ∉ F.admissible s i) : F.w s i x z = 0 := by
  by_contra hn
  exact F.w_ll_q s i x z hn (F.qAdmissible s i z hz)

theorem p_nonneg (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    0 ≤ F.p s i x a := by
  unfold p
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact F.w_nonneg s i x z
  · exact le_rfl

theorem p_le_one (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    F.p s i x a ≤ 1 := by
  rw [← F.w_sum s i x]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : a ∈ z
  · simp [hz]
  · simpa [hz] using F.w_nonneg s i x z

theorem p_predictable (s : S) (i : Fin k) (a : Fin J) :
    predictable i.val (fun x => F.p s i x a) := by
  intro x y hxy
  apply Finset.sum_congr rfl
  intro z _
  rw [show F.w s i x z = F.w s i y z from
    conditional_row_constant (F.P s) (F.q s) i z x y hxy]

/-- The summation adapter preserves the small reference hit mass exactly. -/
theorem reference_hits_eq (s : S) (i : Fin k) (a : Fin J) :
    F.referenceHits s i a = ∑ z, if a ∈ z then F.q s i z else 0 := by
  classical
  unfold referenceHits
  exact Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by
    simp [F.qAdmissible s i z hz])

/-- A site pays at most its list length, even on zero-mass prefixes. -/
theorem sum_p_le {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (s : S) (i : Fin k) (x : path J k) :
    ∑ a, F.p s i x a ≤ m s i := by
  classical
  have hsum : (∑ a, F.p s i x a) =
      ∑ z, F.w s i x z * (z.card : ℝ) := by
    unfold p
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    calc
      ∑ a : Fin J, (if a ∈ z then F.w s i x z else 0) =
          F.w s i x z * ∑ a : Fin J, (if a ∈ z then (1 : ℝ) else 0) := by
        simp [Finset.mul_sum, mul_comm]
      _ = F.w s i x z * (z.card : ℝ) := by simp
  rw [hsum]
  calc
    (∑ z, F.w s i x z * (z.card : ℝ)) ≤ ∑ z, F.w s i x z * (m s i : ℝ) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z ∈ F.admissible s i
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast G.list s i z hz)
          (F.w_nonneg s i x z)
      · simp [F.w_admissible s i x z hz]
    _ = m s i := by rw [← Finset.sum_mul, F.w_sum]; simp

theorem rows_kl_nonneg (s : S) (i : Fin k) (x : path J k) :
    0 ≤ F.rowsKL s i x :=
  kl_nonneg (F.w_nonneg s i x) (F.q_nonneg s i)
    (F.w_sum s i x) (F.q_assembly s i) (F.w_ll_q s i x)

theorem s2_at_nonneg (s : S) : 0 ≤ F.s2At s := by
  unfold s2At
  apply Finset.sum_nonneg
  intro a _
  apply expectation_nonneg (F.P_nonneg s)
  intro x
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem S2_nonneg : 0 ≤ F.S2 := by
  exact Finset.sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s) (F.s2_at_nonneg s)

/-- The actual antipinning step on a prefix row. -/
theorem antipinning_row {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ Real.exp (-6)) (hq : F.smallReference η)
    (s : S) (i : Fin k) (x : path J k) :
    ∑ a, (F.p s i x a) ^ 2 ≤
      (m s i : ℝ) * Real.sqrt η +
      3 * (m s i : ℝ) * F.rowsKL s i x / Real.log (1 / η) := by
  classical
  simpa only [p, rowsKL, Finset.sum_filter] using
    antipinning_square_sum (F.w_nonneg s i x) (F.q_nonneg s i)
      (F.w_sum s i x) (F.q_assembly s i) (F.w_ll_q s i x)
      (fun a : Fin J => univ.filter fun z : targetList J => a ∈ z)
      hη hηsmall
      (fun a => by simpa only [Finset.sum_filter, ← F.reference_hits_eq] using hq s i a)
      (by simpa only [Finset.sum_filter, p] using F.sum_p_le G s i x)

/-- The chain rule in the required reading-field data. -/
theorem k_chain_rule (s : S) :
    F.K s = ∑ i, expectation (F.P s) (F.rowsKL s i) := by
  exact kl_chain_rule (F.q s) (F.P_nonneg s) (F.P_sum s) (F.P_ll_q s)

theorem K_nonneg (s : S) : 0 ≤ F.K s := by
  rw [F.k_chain_rule]
  exact Finset.sum_nonneg fun i _ =>
    expectation_nonneg (F.P_nonneg s) (F.rows_kl_nonneg s i)

theorem Kbar_nonneg : 0 ≤ F.Kbar := by
  exact Finset.sum_nonneg fun s _ => mul_nonneg (F.π_nonneg s) (F.K_nonneg s)

/-- F1 at a fixed initial value, with explicit finite constants. -/
theorem antipinning_at {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ Real.exp (-6)) (hq : F.smallReference η)
    (s : S) :
    F.s2At s ≤ (I : ℝ) * Real.sqrt η +
      3 * mStar * F.K s / Real.log (1 / η) := by
  have hlogη : Real.log η ≤ -6 := by
    simpa using Real.log_le_log hη hηsmall
  have hlog : 0 < Real.log (1 / η) := by
    rw [one_div, Real.log_inv]
    linarith
  have hsite (i : Fin k) (x : path J k) :
      (∑ a, (F.p s i x a) ^ 2) ≤ (m s i : ℝ) * Real.sqrt η +
        3 * mStar * F.rowsKL s i x / Real.log (1 / η) := by
    apply (F.antipinning_row G hη hηsmall hq s i x).trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hlog.le
    have hm : (m s i : ℝ) ≤ mStar := by exact_mod_cast G.single s i
    exact mul_le_mul_of_nonneg_right (by linarith) (F.rows_kl_nonneg s i x)
  calc
    F.s2At s = ∑ i, expectation (F.P s) (fun x => ∑ a, (F.p s i x a) ^ 2) := by
      simp only [s2At, expectation_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ i, expectation (F.P s) (fun x => (m s i : ℝ) * Real.sqrt η +
        3 * mStar * F.rowsKL s i x / Real.log (1 / η)) := by
      exact Finset.sum_le_sum fun i _ => expectation_mono (F.P_nonneg s) (hsite i)
    _ = (∑ i, (m s i : ℝ)) * Real.sqrt η +
        3 * mStar * F.K s / Real.log (1 / η) := by
      simp only [expectation_add, expectation_div_const, expectation_const_mul]
      have hc (v : ℝ) : expectation (F.P s) (fun _ => v) = v := by
        simp [expectation, ← Finset.sum_mul, F.P_sum]
      simp only [hc, Finset.sum_add_distrib, ← Finset.sum_mul, ← sum_div_const,
        ← Finset.mul_sum, ← F.k_chain_rule]
    _ ≤ (I : ℝ) * Real.sqrt η + 3 * mStar * F.K s / Real.log (1 / η) := by
      refine add_le_add ?_ le_rfl
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg η)
      exact_mod_cast G.sum s

/-- Lemma / F1 after averaging over the initial space.
-/
theorem antipinning {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ Real.exp (-6)) (hq : F.smallReference η) :
    F.S2 ≤ F.s2Star I mStar η := by
  calc
    F.S2 ≤ ∑ s, F.π s * ((I : ℝ) * Real.sqrt η +
        3 * mStar * F.K s / Real.log (1 / η)) :=
      Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (F.antipinning_at G hη hηsmall hq s) (F.π_nonneg s)
    _ = F.s2Star I mStar η := by
      unfold s2Star Kbar
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, F.π_sum, one_mul,
        mul_div_assoc, ← sum_div_const, Finset.mul_sum]
      congr 1
      congr 1
      rw [sum_div_const]
      apply Finset.sum_congr rfl
      intro s _
      ring

end ReadField
end LambertDigits.Probability
