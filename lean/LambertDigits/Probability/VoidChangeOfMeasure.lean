import LambertDigits.Probability.VoidProcess
import LambertDigits.Probability.VoidPathAnalysis
import LambertDigits.Probability.EntropyMean

/-!
# The finite void measure change and its entropy costs

The joint original mass has the original initial marginal π and a uniform
cell marginal on exactly `Fin J`. The joint Q law is its tilt by the
terminal void density. The entropy direction used is exclusively KL(Q‖P).
-/
noncomputable section
open scoped BigOperators Classical
open Finset Real
namespace LambertDigits.Probability

/-- The exact KL formula for a density; zero masses are treated separately. -/
theorem kl_density {α : Type*} [Fintype α] (p L : α → ℝ) :
    kl (fun x => p x * L x) p = expectation p (fun x => L x * log (L x)) := by
  unfold kl expectation
  apply sum_congr rfl
  intro x _
  by_cases hp : p x = 0
  · simp [hp]
  · have he : p x * L x / p x = L x := by field_simp
    rw [he]
    ring

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The original law with unchanged initial marginal and uniform cell selection. -/
def sharedP (u : S × Fin J × path J k) : ℝ :=
  (F.π u.1 / (J : ℝ)) * F.P u.1 u.2.2

/-- The new joint law from the terminal cellwise density. -/
def sharedQ (B : ℝ) (u : S × Fin J × path J k) : ℝ :=
  F.sharedP u * F.L B u.1 u.2.1 k u.2.2

/-- The predictable costs of the actual conditional path. -/
def zetaV (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) : ℝ :=
  voidZeta B (fun j => F.pNat s a j x) (fun j => F.hitNat a j x) n

/-- The unnormalized rate-response error under the original law. -/
def rateResponse (B : ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a, ∑ i : Fin k,
    expectation (F.P s) (fun x => (F.L B s a i.val x - 1) * F.p s i x a)

/-- A finite-sum adapter for uniform cell selection. -/
theorem expectation_shared_p (f : S × Fin J × path J k → ℝ) :
    expectation F.sharedP f =
      (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => f (s, a, x))) / J := by
  simp only [expectation, sharedP, Fintype.sum_prod_type]
  rw [sum_div_const]
  apply sum_congr rfl
  intro s _
  rw [mul_sum, sum_div_const]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, sum_div_const]
  apply sum_congr rfl
  intro x _
  ring

theorem shared_p_nonneg (u : S × Fin J × path J k) : 0 ≤ F.sharedP u :=
  mul_nonneg (div_nonneg (F.π_nonneg u.1) (Nat.cast_nonneg J)) (F.P_nonneg u.1 u.2.2)

theorem shared_q_nonneg (B : ℝ) (u : S × Fin J × path J k) :
    0 ≤ F.sharedQ B u :=
  mul_nonneg (F.shared_p_nonneg u) (F.L_nonneg B u.1 u.2.1 k u.2.2)

theorem shared_p_sum (hJ : 0 < J) : ∑ u, F.sharedP u = 1 := by
  have h := F.expectation_shared_p (fun _ => 1)
  simp only [expectation, mul_one, F.P_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← sum_mul, F.π_sum, one_mul] at h
  rw [h]
  exact div_self (by exact_mod_cast hJ.ne' : (J : ℝ) ≠ 0)

theorem shared_q_sum (B : ℝ) (hJ : 0 < J) : ∑ u, F.sharedQ B u = 1 := by
  change expectation F.sharedP (fun u => F.L B u.1 u.2.1 k u.2.2) = 1
  rw [F.expectation_shared_p]
  simp only [F.l_mean_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← sum_mul, F.π_sum, one_mul]
  exact div_self (by exact_mod_cast hJ.ne' : (J : ℝ) ≠ 0)

/-- The direction Q≪P; the reverse direction is not asserted. -/
theorem shared_q_ll_p (B : ℝ) : absoluteContinuous (F.sharedQ B) F.sharedP := by
  intro u hu hp
  apply hu
  simp [sharedQ, hp]

/-- The joint P as a normalized law. -/
def sharedPLaw (hJ : 0 < J) : Law (S × Fin J × path J k) :=
  ⟨F.sharedP, F.shared_p_nonneg, F.shared_p_sum hJ⟩

/-- The joint Q as a normalized law. -/
def sharedQLaw (B : ℝ) (hJ : 0 < J) : Law (S × Fin J × path J k) :=
  ⟨F.sharedQ B, F.shared_q_nonneg B, F.shared_q_sum B hJ⟩

/-- Costs before step n are predictable. -/
theorem zeta_v_predictable (B : ℝ) (s : S) (a : Fin J) (n : ℕ) :
    predictable n (F.zetaV B s a n) := by
  intro x y hxy
  change (if voidActive B (F.pNat s a n x) (F.densityState B s a n x)
    then -log (1 - F.pNat s a n x) else 0) =
    (if voidActive B (F.pNat s a n y) (F.densityState B s a n y)
    then -log (1 - F.pNat s a n y) else 0)
  rw [F.p_nat_predictable s a n x y hxy,
    F.density_state_predictable B s a n x y hxy]

theorem zetaV_nonneg (B : ℝ) (s : S) (a : Fin J) (n : ℕ) (x : path J k) :
    0 ≤ F.zetaV B s a n x :=
  void_zeta_nonneg B _ _ (fun j => F.pNat_nonneg s a j x) n

/-- The cellwise log density as a finite sum of predictable costs. -/
theorem L_log_sum (B : ℝ) (s : S) (a : Fin J) (x : path J k)
    (hx : 0 < F.L B s a k x) :
    log (F.L B s a k x) = ∑ i : Fin k, F.zetaV B s a i.val x := by
  change log (voidPath B (fun j => F.pNat s a j x) (fun j => F.hitNat a j x) k).density =
    ∑ i : Fin k, voidZeta B (fun j => F.pNat s a j x) (fun j => F.hitNat a j x) i.val
  rw [Fin.sum_univ_eq_sum_range]
  exact void_log_density B _ _ (fun j => F.hit_nat_binary a j x) k hx

/-- The cost formula per cell: predictable tests carry the current density. -/
theorem l_log_expectation (B : ℝ) (s : S) (a : Fin J) :
    expectation (F.P s) (fun x => F.L B s a k x * log (F.L B s a k x)) =
      ∑ i : Fin k, expectation (F.P s) (fun x => F.L B s a i.val x * F.zetaV B s a i.val x) := by
  calc
    expectation (F.P s) (fun x => F.L B s a k x * log (F.L B s a k x)) =
        expectation (F.P s) (fun x => ∑ i : Fin k, F.L B s a k x * F.zetaV B s a i.val x) := by
      unfold expectation
      apply sum_congr rfl
      intro x _
      apply congrArg (fun t : ℝ => F.P s x * t)
      dsimp only
      by_cases hz : F.L B s a k x = 0
      · simp [hz]
      · have hx : 0 < F.L B s a k x := lt_of_le_of_ne (F.L_nonneg B s a k x) (Ne.symm hz)
        rw [F.L_log_sum B s a x hx, mul_sum]
    _ = ∑ i : Fin k, expectation (F.P s) (fun x => F.L B s a k x * F.zetaV B s a i.val x) :=
      expectation_sum _ _
    _ = ∑ i : Fin k, expectation (F.P s) (fun x => F.L B s a i.val x * F.zetaV B s a i.val x) := by
      apply sum_congr rfl
      intro i _
      simpa only [mul_comm] using
        F.L_terminal_test B s a i.val i.isLt.le (F.zetaV B s a i.val)
          (F.zeta_v_predictable B s a i.val)

/-- The exact joint F5 cost formula. The direction is KL(Q‖P). -/
theorem kl_shared_q_p (B : ℝ) :
    kl (F.sharedQ B) F.sharedP =
      (∑ s, F.π s * ∑ a, ∑ i : Fin k,
        expectation (F.P s) (fun x => F.L B s a i.val x * F.zetaV B s a i.val x)) / J := by
  change kl (fun u => F.sharedP u * F.L B u.1 u.2.1 k u.2.2) F.sharedP = _
  rw [kl_density, F.expectation_shared_p]
  simp_rw [F.l_log_expectation]

/-- The paper form with factor 1/J before the joint cost sum. -/
theorem kl_shared_q_p_one_div (B : ℝ) :
    kl (F.sharedQ B) F.sharedP =
      (1 / (J : ℝ)) * (∑ s, F.π s * ∑ a, ∑ i : Fin k,
        expectation (F.P s) (fun x => F.L B s a i.val x * F.zetaV B s a i.val x)) := by
  rw [F.kl_shared_q_p]
  ring

/-- The pointwise cost estimate on the concrete reading field. -/
theorem L_zeta_le {B : ℝ} (hB : 1 ≤ B) (s : S) (a : Fin J)
    (i : Fin k) (x : path J k) :
    F.L B s a i.val x * F.zetaV B s a i.val x ≤
      F.L B s a i.val x * F.p s i x a + 4 * B * (F.p s i x a) ^ 2 := by
  simpa only [pNat_fin, L, zetaV, densityState] using
    void_weighted_cost_le B (fun j => F.pNat s a j x) (fun j => F.hitNat a j x)
      hB (fun j => F.pNat_nonneg s a j x) (fun j => F.hit_nat_binary a j x) i.val

/-- Expected actual rates agree with expected hit indicators. -/
theorem void_rate_expectation (s : S) (a : Fin J) (i : Fin k) :
    expectation (F.P s) (fun x => F.p s i x a) = expectation (F.P s) (fun x => hits x i a) := by
  have h := F.void_hits_innovation_test s a i (fun _ => 1) (predictable.constant i.val 1)
  simp only [one_mul, expectation_sub] at h
  linarith

/-- The first moment of rates, without a new law. -/
theorem void_rate_sum_expectation (s : S) (a : Fin J) :
    (∑ i : Fin k, expectation (F.P s) (fun x => F.p s i x a)) =
      expectation (F.P s) (fun x => N x a) := by
  simp_rw [F.void_rate_expectation]
  simp only [N, expectation_sum]

/-- Decomposition of the cost majorant into the rate response,
actual first moment and conditional square sum. -/
theorem cost_majorant_cell (B : ℝ) (s : S) (a : Fin J) :
    (∑ i : Fin k, expectation (F.P s) (fun x =>
      F.L B s a i.val x * F.p s i x a + 4 * B * (F.p s i x a) ^ 2)) =
      (∑ i : Fin k, expectation (F.P s) (fun x =>
        (F.L B s a i.val x - 1) * F.p s i x a)) +
      expectation (F.P s) (fun x => N x a) +
      4 * B * expectation (F.P s) (fun x => ∑ i : Fin k, (F.p s i x a) ^ 2) := by
  have hi (i : Fin k) :
      expectation (F.P s) (fun x => F.L B s a i.val x * F.p s i x a + 4 * B * (F.p s i x a) ^ 2) =
      expectation (F.P s) (fun x => (F.L B s a i.val x - 1) * F.p s i x a) +
      expectation (F.P s) (fun x => F.p s i x a) +
      4 * B * expectation (F.P s) (fun x => (F.p s i x a) ^ 2) := by
    rw [← expectation_const_mul, ← expectation_add, ← expectation_add]
    unfold expectation
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [hi]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, F.void_rate_sum_expectation]
  rw [expectation_sum]

/-- The complete cost estimate before inserting the DV response bound.
All three terms on the right are computed exclusively under the original law. -/
theorem kl_shared_q_p_le {B : ℝ} (hB : 1 ≤ B) :
    kl (F.sharedQ B) F.sharedP ≤
      F.b + F.rateResponse B / J + 4 * B * F.S2 / J := by
  have hnum :
      (∑ s, F.π s * ∑ a, ∑ i : Fin k,
        expectation (F.P s) (fun x => F.L B s a i.val x * F.zetaV B s a i.val x)) ≤
      ∑ s, F.π s * ∑ a, ∑ i : Fin k,
        expectation (F.P s) (fun x => F.L B s a i.val x * F.p s i x a + 4 * B * (F.p s i x a) ^ 2) := by
    apply sum_le_sum
    intro s _
    apply mul_le_mul_of_nonneg_left _ (F.π_nonneg s)
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro i _
    exact expectation_mono (F.P_nonneg s) (fun x => F.L_zeta_le hB s a i x)
  have hsq : (∑ s, F.π s * ∑ a,
      4 * B * expectation (F.P s) (fun x => ∑ i : Fin k, (F.p s i x a) ^ 2)) = 4 * B * F.S2 := by
    unfold S2 s2At
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    rw [← mul_sum]
    ring
  have hcalc :
      (∑ s, F.π s * ∑ a, ∑ i : Fin k,
        expectation (F.P s) (fun x => F.L B s a i.val x * F.p s i x a + 4 * B * (F.p s i x a) ^ 2)) =
      F.rateResponse B + (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => N x a)) + 4 * B * F.S2 := by
    simp_rw [F.cost_majorant_cell B]
    simp only [sum_add_distrib, mul_add]
    rw [hsq]
    rfl
  rw [hcalc] at hnum
  rw [F.kl_shared_q_p]
  calc
    _ ≤ (F.rateResponse B + (∑ s, F.π s * ∑ a, expectation (F.P s) (fun x => N x a)) +
        4 * B * F.S2) / J := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg J)
    _ = F.b + F.rateResponse B / J + 4 * B * F.S2 / J := by unfold b; ring

/-- Expectation under Q as density weighting under the joint original law. -/
theorem expectation_shared_q_density (B : ℝ) (f : S × Fin J × path J k → ℝ) :
    expectation (F.sharedQ B) f =
      expectation F.sharedP (fun u => F.L B u.1 u.2.1 k u.2.2 * f u) := by
  unfold expectation sharedQ
  apply sum_congr rfl
  intro u _
  ring

/-- The sum adapter under Q; the cell marginal remains uniform. -/
theorem expectation_shared_q (B : ℝ) (f : S × Fin J × path J k → ℝ) :
    expectation (F.sharedQ B) f =
      (∑ s, F.π s * ∑ a, expectation (F.P s)
        (fun x => F.L B s a k x * f (s, a, x))) / J := by
  rw [F.expectation_shared_q_density, F.expectation_shared_p]

/-- KL costs are the Q expectation of the terminal log density. -/
theorem kl_eq_expectation_q_log (B : ℝ) :
    kl (F.sharedQ B) F.sharedP =
      expectation (F.sharedQ B) (fun u => log (F.L B u.1 u.2.1 k u.2.2)) := by
  rw [F.expectation_shared_q_density]
  exact kl_density F.sharedP (fun u => F.L B u.1 u.2.1 k u.2.2)

end ReadField
end LambertDigits.Probability
