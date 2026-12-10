import LambertDigits.Probability.Antipinning
import LambertDigits.Probability.Supermartingale
import LambertDigits.Probability.EntropyMean
import LambertDigits.Probability.EntropyOptimization

/-!
# Common weighted DV dilution

The predictable weights contain either the cell stops from
`prop:inc-dilution` or the frozen likelihood weights from `prop:inc-void`.
The hypothetical co-degree is needed only for admissible fixed lists.
The entire entropy budget remains under the original law.
On inadmissible hypothetical lists, the test is exactly zero.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField

variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- A cell's weighted earlier innovations, strictly before site i. -/
def weightedInnovation (β : S → Fin k → path J k → Fin J → ℝ)
    (s : S) (i : Fin k) (x : path J k) (a : Fin J) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin k => j.val < i.val),
    β s j x a * (hits x j a - F.p s j x a)

/-- A fixed hypothetical list in the entropy test; zero outside the admissible
family, where neither q nor the conditional row has mass. -/
def weightedTest (β : S → Fin k → path J k → Fin J → ℝ)
    (s : S) (i : Fin k) (x : path J k) (z : targetList J) : ℝ :=
  if z ∈ F.admissible s i then ∑ a ∈ z, F.weightedInnovation β s i x a else 0

/-- The response of the actual rates to earlier weighted innovations. -/
def weightedResponse (β : S → Fin k → path J k → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ i, expectation (F.P s) (fun x =>
    ∑ a, F.weightedInnovation β s i x a * F.p s i x a)

private def listsIncrement (β : S → Fin k → path J k → Fin J → ℝ)
    (s : S) (i : Fin k) (z : targetList J) (j : Fin k) (x : path J k) : ℝ :=
  if j.val < i.val then ∑ a ∈ z, β s j x a * hits x j a else 0

private def listsRate (β : S → Fin k → path J k → Fin J → ℝ)
    (s : S) (i : Fin k) (z : targetList J) (j : Fin k) (x : path J k) : ℝ :=
  if j.val < i.val then ∑ a ∈ z, β s j x a * F.p s j x a else 0

theorem conditional_expectation_hits (s : S) (i : Fin k) (a : Fin J)
    (x : path J k) (hx : F.P s x ≠ 0) :
    conditionalExpectation (F.P s) i.val (fun y => hits y i a) x = F.p s i x a := by
  have h := conditional_expectation_row (F.q s) i
    (fun (_ : path J k) z => if a ∈ z then (1 : ℝ) else 0)
    (fun z => predictable.constant _ _)
    (prefix_mass_pos (F.P_nonneg s) i.val hx).ne'
  simpa only [hits, p, w, mul_ite, mul_one, mul_zero] using h

omit [Fintype S] in
private theorem lists_increment_adapted
    (β : S → Fin k → path J k → Fin J → ℝ)
    (hβ : ∀ s j a, predictable j.val (fun x => β s j x a))
    (s : S) (i : Fin k) (z : targetList J) (j : Fin k) :
    predictable (j.val + 1) (listsIncrement β s i z j) := by
  intro x y hxy
  unfold listsIncrement
  split_ifs
  · apply Finset.sum_congr rfl
    intro a _
    rw [show β s j x a = β s j y a from hβ s j a x y (hxy.mono (Nat.le_succ _))]
    simp only [hits, hxy j (Nat.lt_succ_self _)]
  · rfl

private theorem lists_rate_predictable
    (β : S → Fin k → path J k → Fin J → ℝ)
    (hβ : ∀ s j a, predictable j.val (fun x => β s j x a))
    (s : S) (i : Fin k) (z : targetList J) (j : Fin k) :
    predictable j.val (F.listsRate β s i z j) := by
  intro x y hxy
  unfold listsRate
  split_ifs
  · apply Finset.sum_congr rfl
    intro a _
    rw [show β s j x a = β s j y a from hβ s j a x y hxy,
      show F.p s j x a = F.p s j y a from F.p_predictable s j a x y hxy]
  · rfl

private theorem lists_increment_mean
    (β : S → Fin k → path J k → Fin J → ℝ)
    (hβ : ∀ s j a, predictable j.val (fun x => β s j x a))
    (s : S) (i : Fin k) (z : targetList J) (j : Fin k)
    (x : path J k) (hx : F.P s x ≠ 0) :
    conditionalExpectation (F.P s) j.val (listsIncrement β s i z j) x =
      F.listsRate β s i z j x := by
  change conditionalExpectation (F.P s) j.val
    (fun y => if j.val < i.val then ∑ a ∈ z, β s j y a * hits y j a else 0) x =
      if j.val < i.val then ∑ a ∈ z, β s j x a * F.p s j x a else 0
  by_cases hji : j.val < i.val
  · simp only [hji, if_true]
    rw [conditional_expectation_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [conditional_expectation_mul_predictable (F.P s) j.val
      (fun y => hits y j a) (fun y => β s j y a) (hβ s j a)]
    rw [F.conditional_expectation_hits s j a x hx]
  · simp [hji, conditionalExpectation]

private theorem lists_increment_bound
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ) {B0 : ℝ} (hB0 : 0 ≤ B0)
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a ∧ β s j x a ≤ B0)
    (s : S) (i : Fin k) (z : targetList J) (hz : z ∈ F.admissible s i)
    (j : Fin k) (x : path J k) (hx : F.P s x ≠ 0) :
    0 ≤ listsIncrement β s i z j x ∧ listsIncrement β s i z j x ≤ B0 * c := by
  by_cases hji : j.val < i.val
  · simp only [listsIncrement, hji, if_true]
    constructor
    · exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (hβ s j x a hx).1 (hits_nonneg x j a)
    · have hinter : (∑ a ∈ z, β s j x a * hits x j a) =
          ∑ a ∈ z ∩ x j, β s j x a := by
        simp only [hits, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
      rw [hinter]
      have hne : i ≠ j := by intro h; subst j; exact (lt_irrefl _) hji
      calc
        (∑ a ∈ z ∩ x j, β s j x a) ≤ ∑ _a ∈ z ∩ x j, B0 :=
          Finset.sum_le_sum fun a _ => (hβ s j x a hx).2
        _ = B0 * ((z ∩ x j).card : ℝ) := by simp [mul_comm]
        _ ≤ B0 * c := mul_le_mul_of_nonneg_left
          (by exact_mod_cast G.codegree s i j hne z hz (x j) (F.pAdmissible s x hx j)) hB0
  · simp [listsIncrement, hji, mul_nonneg hB0 (Nat.cast_nonneg c)]

private theorem lists_rate_path_bound
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ) {V0 : ℝ} (hV0 : 0 ≤ V0)
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a)
    (hbudget : ∀ s x a, F.P s x ≠ 0 →
      (∑ j, β s j x a * F.p s j x a) ≤ V0)
    (s : S) (i : Fin k) (z : targetList J) (hz : z ∈ F.admissible s i)
    (x : path J k) (hx : F.P s x ≠ 0) :
    (∑ j, F.listsRate β s i z j x) ≤ V0 * m s i := by
  calc
    _ ≤ ∑ j, ∑ a ∈ z, β s j x a * F.p s j x a := by
      apply Finset.sum_le_sum
      intro j _
      unfold listsRate
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun a _ =>
          mul_nonneg (hβ s j x a hx) (F.p_nonneg s j x a)
    _ = ∑ a ∈ z, ∑ j, β s j x a * F.p s j x a := Finset.sum_comm
    _ ≤ ∑ _a ∈ z, V0 := Finset.sum_le_sum fun a _ => hbudget s x a hx
    _ = V0 * (z.card : ℝ) := by simp [mul_comm]
    _ ≤ V0 * m s i := mul_le_mul_of_nonneg_left
      (by exact_mod_cast G.list s i z hz) hV0

private theorem weighted_test_eq_innovation_sum
    (β : S → Fin k → path J k → Fin J → ℝ)
    (s : S) (i : Fin k) (z : targetList J) (hz : z ∈ F.admissible s i) (x : path J k) :
    F.weightedTest β s i x z =
      ∑ j, (listsIncrement β s i z j x - F.listsRate β s i z j x) := by
  simp only [weightedTest, hz, if_true, weightedInnovation, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j.val < i.val
  · simp only [listsIncrement, listsRate, hji, if_true, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp [listsIncrement, listsRate, hji]

/-- The test against a fixed hypothetical list has mean zero under the
actual past. This requires no bound on the weights. -/
theorem weighted_test_mean_zero
    (β : S → Fin k → path J k → Fin J → ℝ)
    (hβ : ∀ s j a, predictable j.val (fun x => β s j x a))
    (s : S) (i : Fin k) (z : targetList J) :
    expectation (F.P s) (fun x => F.weightedTest β s i x z) = 0 := by
  by_cases hz : z ∈ F.admissible s i
  · simp_rw [F.weighted_test_eq_innovation_sum β s i z hz]
    exact innovation_sum_mean_zero (F.law s)
      (listsIncrement β s i z) (F.listsRate β s i z)
      (F.lists_increment_mean β hβ s i z)
  · simp [weightedTest, hz, expectation]

/-- The exponential moment of the fixed test. In the invoked supermartingale
theorem, the path bound is used only after iteration. -/
theorem weighted_test_moment
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ)
    {B0 V0 : ℝ} (hB0 : 0 ≤ B0) (hV0 : 0 ≤ V0)
    (hvor : ∀ s j a, predictable j.val (fun x => β s j x a))
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a ∧ β s j x a ≤ B0)
    (hbudget : ∀ s x a, F.P s x ≠ 0 →
      (∑ j, β s j x a * F.p s j x a) ≤ V0)
    (s : S) (i : Fin k) (z : targetList J) (θ : ℝ)
    (hθ : |θ| * (B0 * c) ≤ 1) :
    expectation (F.P s) (fun x => Real.exp (θ * F.weightedTest β s i x z)) ≤
      Real.exp (θ ^ 2 * (B0 * c) * (V0 * m s i)) := by
  by_cases hz : z ∈ F.admissible s i
  · simp_rw [F.weighted_test_eq_innovation_sum β s i z hz]
    exact exponential_moment_with_path_bound (F.law s)
      (listsIncrement β s i z) (F.listsRate β s i z)
      (B0 * c) θ (V0 * m s i) (mul_nonneg hB0 (Nat.cast_nonneg c))
      (lists_increment_adapted β hvor s i z)
      (F.lists_rate_predictable β hvor s i z)
      (F.lists_increment_bound G β hB0 hβ s i z hz)
      (F.lists_increment_mean β hvor s i z) hθ
      (F.lists_rate_path_bound G β hV0 (fun s j x a hx => (hβ s j x a hx).1)
        hbudget s i z hz)
  · simp only [weightedTest, hz, if_false, mul_zero, Real.exp_zero]
    have hc : expectation (F.P s) (fun _ => (1 : ℝ)) = 1 := by
      simp [expectation, F.P_sum]
    rw [hc]
    have hnonneg : 0 ≤ θ ^ 2 * (B0 * c) * (V0 * m s i) := by positivity
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hnonneg

/-- Exchanging the finite list and cell sums. Zero mass outside
admissible lists is used explicitly. -/
theorem weighted_test_row_mean
    (β : S → Fin k → path J k → Fin J → ℝ)
    (s : S) (i : Fin k) (x : path J k) :
    (∑ z, F.w s i x z * F.weightedTest β s i x z) =
      ∑ a, F.weightedInnovation β s i x a * F.p s i x a := by
  calc
    _ = ∑ z, F.w s i x z * ∑ a ∈ z, F.weightedInnovation β s i x a := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z ∈ F.admissible s i
      · simp [weightedTest, hz]
      · simp [weightedTest, hz, F.w_admissible s i x z hz]
    _ = ∑ z, ∑ a : Fin J, if a ∈ z then
        F.w s i x z * F.weightedInnovation β s i x a else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ a : Fin J, ∑ z, if a ∈ z then
        F.w s i x z * F.weightedInnovation β s i x a else 0 := Finset.sum_comm
    _ = ∑ a, F.weightedInnovation β s i x a * F.p s i x a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [p, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> ring

/-- The q-weighted test response vanishes only after averaging under P,
not pointwise and not under a product law for the past. -/
theorem weighted_test_response
    (β : S → Fin k → path J k → Fin J → ℝ)
    (hvor : ∀ s j a, predictable j.val (fun x => β s j x a))
    (s : S) (i : Fin k) :
    expectation (F.P s) (fun x => ∑ z,
      (F.w s i x z - F.q s i z) * F.weightedTest β s i x z) =
      expectation (F.P s) (fun x =>
        ∑ a, F.weightedInnovation β s i x a * F.p s i x a) := by
  have hqzero : expectation (F.P s)
      (fun x => ∑ z, F.q s i z * F.weightedTest β s i x z) = 0 := by
    change expectation (F.P s) (fun x => expectation (F.q s i)
      (fun z => F.weightedTest β s i x z)) = 0
    rw [expectation_comm]
    simp_rw [F.weighted_test_mean_zero β hvor s i]
    exact expectation_zero _
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [expectation_sub, hqzero, sub_zero]
  congr 1
  funext x
  exact F.weighted_test_row_mean β s i x

/-- The finite θ bound for one site, already averaged over its actual past. -/
theorem weighted_dv_site
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ)
    {B0 V0 : ℝ} (hB0 : 0 ≤ B0) (hV0 : 0 ≤ V0)
    (hvor : ∀ s j a, predictable j.val (fun x => β s j x a))
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a ∧ β s j x a ≤ B0)
    (hbudget : ∀ s x a, F.P s x ≠ 0 →
      (∑ j, β s j x a * F.p s j x a) ≤ V0)
    (s : S) (i : Fin k) {θ : ℝ} (hθ : 0 < θ) (hθC : θ * (B0 * c) ≤ 1) :
    |expectation (F.P s) (fun x =>
      ∑ a, F.weightedInnovation β s i x a * F.p s i x a)| ≤
        expectation (F.P s) (F.rowsKL s i) / θ + θ * (B0 * c) * V0 * m s i := by
  have ha : |θ| * (B0 * c) ≤ 1 := by rwa [abs_of_pos hθ]
  have han : |-θ| * (B0 * c) ≤ 1 := by simpa using ha
  have hb := kl_innovation_mean_abs
    (F.P_nonneg s) (F.P_sum s) (F.w_nonneg s i) (F.w_sum s i)
    (F.q_nonneg s i) (F.q_assembly s i) (F.w_ll_q s i)
    (F.weightedTest β s i) hθ
    (F.weighted_test_mean_zero β hvor s i)
    (fun z => F.weighted_test_moment G β hB0 hV0 hvor hβ hbudget s i z θ ha)
    (fun z => by
      simpa only [neg_sq] using
        F.weighted_test_moment G β hB0 hV0 hvor hβ hbudget s i z (-θ) han)
  rw [F.weighted_test_response β hvor s i] at hb
  calc
    _ ≤ (expectation (F.P s) (F.rowsKL s i) +
        θ ^ 2 * (B0 * c) * (V0 * m s i)) / θ := hb
    _ = expectation (F.P s) (F.rowsKL s i) / θ + θ * (B0 * c) * V0 * m s i := by
      field_simp

/-- Summing over all sites at a fixed initial value. Each site is still
paid for by its original row entropy. -/
theorem weighted_dv_at
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ)
    {B0 V0 : ℝ} (hB0 : 0 ≤ B0) (hV0 : 0 ≤ V0)
    (hvor : ∀ s j a, predictable j.val (fun x => β s j x a))
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a ∧ β s j x a ≤ B0)
    (hbudget : ∀ s x a, F.P s x ≠ 0 →
      (∑ j, β s j x a * F.p s j x a) ≤ V0)
    (s : S) {θ : ℝ} (hθ : 0 < θ) (hθC : θ * (B0 * c) ≤ 1) :
    |∑ i, expectation (F.P s) (fun x =>
      ∑ a, F.weightedInnovation β s i x a * F.p s i x a)| ≤
        F.K s / θ + θ * (B0 * c) * V0 * I := by
  calc
    _ ≤ ∑ i, |expectation (F.P s) (fun x =>
        ∑ a, F.weightedInnovation β s i x a * F.p s i x a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (expectation (F.P s) (F.rowsKL s i) / θ +
        θ * (B0 * c) * V0 * m s i) :=
      Finset.sum_le_sum fun i _ => F.weighted_dv_site G β hB0 hV0 hvor hβ hbudget s i hθ hθC
    _ = F.K s / θ + θ * (B0 * c) * V0 * (∑ i, (m s i : ℝ)) := by
      rw [Finset.sum_add_distrib, ← sum_div_const, ← Finset.mul_sum, ← F.k_chain_rule]
    _ ≤ F.K s / θ + θ * (B0 * c) * V0 * I := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left
      · exact_mod_cast G.sum s
      · positivity

/-- Weighted DV dilution after initial averaging, with free admissible θ.
The common cell count does not yet play a role here. -/
theorem weighted_dv_theta
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ)
    {B0 V0 : ℝ} (hB0 : 0 ≤ B0) (hV0 : 0 ≤ V0)
    (hvor : ∀ s j a, predictable j.val (fun x => β s j x a))
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a ∧ β s j x a ≤ B0)
    (hbudget : ∀ s x a, F.P s x ≠ 0 →
      (∑ j, β s j x a * F.p s j x a) ≤ V0)
    {θ : ℝ} (hθ : 0 < θ) (hθC : θ * (B0 * c) ≤ 1) :
    |F.weightedResponse β| ≤ F.Kbar / θ + θ * (B0 * c) * V0 * I := by
  unfold weightedResponse
  calc
    _ ≤ ∑ s, |F.π s * ∑ i, expectation (F.P s) (fun x =>
        ∑ a, F.weightedInnovation β s i x a * F.p s i x a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, F.π s * |∑ i, expectation (F.P s) (fun x =>
        ∑ a, F.weightedInnovation β s i x a * F.p s i x a)| := by
      apply Finset.sum_congr rfl
      intro s _
      rw [abs_mul, abs_of_nonneg (F.π_nonneg s)]
    _ ≤ ∑ s, F.π s * (F.K s / θ + θ * (B0 * c) * V0 * I) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (F.weighted_dv_at G β hB0 hV0 hvor hβ hbudget s hθ hθC) (F.π_nonneg s)
    _ = F.Kbar / θ + θ * (B0 * c) * V0 * I := by
      simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc,
        ← sum_div_const, ← Finset.sum_mul, F.π_sum, one_mul, Kbar]

/-- The common optimized theorem for F2 and F5. For F2 set `=1,V0=A`;
for F5 set `=V0=2 B_v`. The two KL directions are not interchanged here:
`Kbar` is exclusively the original budget.
-/
theorem weighted_dv
    {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m)
    (β : S → Fin k → path J k → Fin J → ℝ)
    {B0 V0 : ℝ} (hB0 : 0 < B0) (hV0 : 0 ≤ V0)
    (hvor : ∀ s j a, predictable j.val (fun x => β s j x a))
    (hβ : ∀ s j x a, F.P s x ≠ 0 → 0 ≤ β s j x a ∧ β s j x a ≤ B0)
    (hbudget : ∀ s x a, F.P s x ≠ 0 →
      (∑ j, β s j x a * F.p s j x a) ≤ V0) :
    |F.weightedResponse β| ≤
      B0 * c * F.Kbar + 2 * Real.sqrt (B0 * c * V0 * I * F.Kbar) := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one G.c_pos
  have hC : 0 < B0 * c := mul_pos hB0 hc
  apply entropy_bound_optimized hC F.Kbar_nonneg (show 0 ≤ B0 * c * V0 * I by positivity)
  intro θ hθ hθC
  have hprod : θ * (B0 * c) ≤ 1 := (le_div_iff₀ hC).mp hθC
  have hb := F.weighted_dv_theta G β hB0.le hV0 hvor hβ hbudget hθ hprod
  convert hb using 1
  ring

#print axioms weighted_dv_theta
#print axioms weighted_dv

end ReadField
end LambertDigits.Probability
