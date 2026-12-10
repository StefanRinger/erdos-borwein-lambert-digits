import LambertDigits.Probability.WeightedDV
import LambertDigits.Probability.Stopped

/-! # Proposition / F2: predictable cell stops and DV

The central algebraic step is established as an exact identity:
after taking expectations, only innovations strictly before the rate
being tested remain. Deterministic target values disappear because
the stopped martingale part has mean zero.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField

variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- Predictable 0/1 weights strictly before the first rate crossing. -/
def stopWeight (A : ℝ) (s : S) (i : Fin k) (x : path J k) (a : Fin J) : ℝ :=
  if F.beforeStop A s x a i then 1 else 0

theorem stop_weight_predictable (A : ℝ) (s : S) (i : Fin k) (a : Fin J) :
    predictable i.val (fun x => F.stopWeight A s i x a) := by
  intro x y hxy
  dsimp only [stopWeight]
  rw [show F.beforeStop A s x a i = F.beforeStop A s y a i from
    F.before_stop_predictable A s a i x y hxy]

theorem stop_weight_bound (A : ℝ) (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    0 ≤ F.stopWeight A s i x a ∧ F.stopWeight A s i x a ≤ 1 := by
  unfold stopWeight
  split_ifs <;> norm_num

theorem stop_weight_budget (A : ℝ) (hA : 0 ≤ A) (s : S) (x : path J k) (a : Fin J) :
    (∑ i, F.stopWeight A s i x a * F.p s i x a) ≤ A := by
  simpa only [stopWeight, ite_mul, one_mul, zero_mul, lambdaBefore] using
    F.lambda_before_le A hA s x a

/-- The concrete stopped martingale part is the sum of weighted
current innovations. -/
theorem m_before_eq_weighted_sum (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    F.mBefore A s x a = ∑ j,
      F.stopWeight A s j x a * (hits x j a - F.p s j x a) := by
  unfold mBefore nBefore lambdaBefore
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : F.beforeStop A s x a j <;> simp [stopWeight, hj]

theorem m_before_mean_zero (A : ℝ) (s : S) (a : Fin J) :
    expectation (F.P s) (fun x => F.mBefore A s x a) = 0 := by
  simp_rw [F.m_before_eq_weighted_sum A s, expectation_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact F.hits_innovation_test s j a
    (fun x => F.stopWeight A s j x a) (F.stop_weight_predictable A s j a)

/-- A rate known before site i is orthogonal to all innovations from
site i onward, including the innovation of the same site. -/
theorem rate_later_innovation_zero (A : ℝ) (s : S) (a : Fin J)
    (i j : Fin k) (hij : i.val ≤ j.val) :
    expectation (F.P s) (fun x => F.p s i x a * F.stopWeight A s j x a *
      (hits x j a - F.p s j x a)) = 0 := by
  exact F.hits_innovation_test s j a _
    (((F.p_predictable s i a).mono hij).mul (F.stop_weight_predictable A s j a))

/-- In the cross-expectation against p_i, exactly the strictly earlier
stopped innovations remain. -/
theorem rate_m_before_early (A : ℝ) (s : S) (a : Fin J) (i : Fin k) :
    expectation (F.P s) (fun x => F.p s i x a * F.mBefore A s x a) =
      expectation (F.P s) (fun x => F.p s i x a *
        F.weightedInnovation (F.stopWeight A) s i x a) := by
  let t (j : Fin k) (x : path J k) :=
    F.p s i x a * F.stopWeight A s j x a * (hits x j a - F.p s j x a)
  have he (x : path J k) : F.p s i x a * F.mBefore A s x a = ∑ j, t j x := by
    rw [F.m_before_eq_weighted_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [t]
    ring
  calc
    _ = ∑ j, expectation (F.P s) (t j) := by
      simp_rw [he, expectation_sum]
    _ = ∑ j, expectation (F.P s) (fun x => if j.val < i.val then t j x else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j.val < i.val
      · simp [hji]
      · simp only [hji, if_false, expectation_zero]
        exact F.rate_later_innovation_zero A s a i j (le_of_not_gt hji)
    _ = expectation (F.P s) (fun x => F.p s i x a *
        F.weightedInnovation (F.stopWeight A) s i x a) := by
      rw [← expectation_sum]
      congr 1
      funext x
      unfold weightedInnovation
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j.val < i.val <;> simp [hji, t, mul_assoc]

/-- The exact cellwise F2 cross-term identity for an arbitrary fixed target. -/
theorem thinning_cell_identity (A : ℝ) (s : S) (a : Fin J) (lam : ℝ) :
    expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mBefore A s x a) =
      ∑ i, expectation (F.P s) (fun x =>
        F.weightedInnovation (F.stopWeight A) s i x a * F.p s i x a) := by
  have hcenter : expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam) * F.mBefore A s x a) =
        expectation (F.P s) (fun x => F.Lambda s x a * F.mBefore A s x a) := by
    simp only [sub_mul]
    rw [expectation_sub, expectation_const_mul, F.m_before_mean_zero, mul_zero, sub_zero]
  rw [hcenter]
  calc
    _ = ∑ i, expectation (F.P s) (fun x => F.p s i x a * F.mBefore A s x a) := by
      simp only [Lambda, Finset.sum_mul, expectation_sum]
    _ = ∑ i, expectation (F.P s) (fun x => F.p s i x a *
        F.weightedInnovation (F.stopWeight A) s i x a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact F.rate_m_before_early A s a i
    _ = _ := by simp only [mul_comm]

theorem thinning_identity_at (A : ℝ) (lam : S → Fin J → ℝ) (s : S) :
    (∑ a, expectation (F.P s) (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)) =
      ∑ i, expectation (F.P s) (fun x => ∑ a,
        F.weightedInnovation (F.stopWeight A) s i x a * F.p s i x a) := by
  simp_rw [F.thinning_cell_identity A s]
  rw [Finset.sum_comm]
  simp only [expectation_sum]

/-- The identity averaged over initial data; targets may depend
arbitrarily on s, but not on the later path. -/
theorem thinning_identity (A : ℝ) (lam : S → Fin J → ℝ) :
    (∑ s, F.π s * ∑ a, expectation (F.P s)
      (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)) =
      F.weightedResponse (F.stopWeight A) := by
  unfold weightedResponse
  apply Finset.sum_congr rfl
  intro s _
  rw [F.thinning_identity_at]

/-- F2 at fixed s, for every admissible positive test parameter. -/
theorem thinning_theta_at
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A : ℝ} (hA : 0 < A)
    (lam : S → Fin J → ℝ) (s : S) {θ : ℝ} (hθ : 0 < θ) (hθc : θ ≤ 1 / (c : ℝ)) :
    |∑ a, expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤
      F.K s / θ + θ * c * A * I := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one G.c_pos
  rw [F.thinning_identity_at]
  have hb := F.weighted_dv_at G (F.stopWeight A) (by norm_num : (0 : ℝ) ≤ 1) hA.le
    (F.stop_weight_predictable A)
    (fun s j x a _ => F.stop_weight_bound A s j x a)
    (fun s x a _ => F.stop_weight_budget A hA.le s x a) s hθ
    (by simpa only [one_mul] using (le_div_iff₀ hc).mp hθc)
  simpa only [one_mul] using hb

/-- F2 after initial averaging, with free θ. -/
theorem thinning_theta
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A : ℝ} (hA : 0 < A)
    (lam : S → Fin J → ℝ) {θ : ℝ} (hθ : 0 < θ) (hθc : θ ≤ 1 / (c : ℝ)) :
    |∑ s, F.π s * ∑ a, expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤
      F.Kbar / θ + θ * c * A * I := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one G.c_pos
  rw [F.thinning_identity]
  have hb := F.weighted_dv_theta G (F.stopWeight A) (by norm_num : (0 : ℝ) ≤ 1) hA.le
    (F.stop_weight_predictable A)
    (fun s j x a _ => F.stop_weight_bound A s j x a)
    (fun s x a _ => F.stop_weight_budget A hA.le s x a) hθ
    (by simpa only [one_mul] using (le_div_iff₀ hc).mp hθc)
  simpa only [one_mul] using hb

/-- The optimized finite F2 bound at a fixed initial value. -/
theorem thinning_at
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A : ℝ} (hA : 0 < A)
    (lam : S → Fin J → ℝ) (s : S) :
    |∑ a, expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤
      (c : ℝ) * F.K s + 2 * Real.sqrt ((c : ℝ) * A * I * F.K s) := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one G.c_pos
  apply entropy_bound_optimized hc (F.K_nonneg s) (show 0 ≤ (c : ℝ) * A * I by positivity)
  intro θ hθ hθc
  have hb := F.thinning_theta_at G hA lam s hθ hθc
  convert hb using 1
  ring

/-- Proposition / F2: the optimized bound for arbitrary deterministic
targets after initial averaging, without an additional F2 assumption.
-/
theorem thinning
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) {A : ℝ} (hA : 0 < A)
    (lam : S → Fin J → ℝ) :
    |∑ s, F.π s * ∑ a, expectation (F.P s) (fun x =>
      (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤ F.DV I c A := by
  rw [F.thinning_identity]
  have hb := F.weighted_dv G (F.stopWeight A) (by norm_num : (0 : ℝ) < 1) hA.le
    (F.stop_weight_predictable A)
    (fun s j x a _ => F.stop_weight_bound A s j x a)
    (fun s x a _ => F.stop_weight_budget A hA.le s x a)
  simpa only [one_mul, DV] using hb

#print axioms thinning_theta_at
#print axioms thinning_theta
#print axioms thinning_at
#print axioms thinning

end ReadField
end LambertDigits.Probability
