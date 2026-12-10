import LambertDigits.Probability.Collision

/-!
# F2 and F3 on cell subfamilies fixed in advance

Unlike cell projection, the original filtration remains unchanged here.
The fixed subfamily mask is incorporated into the predictable weights.
The entropy budget remains the original Kbar; the random stopping set
is explicitly inside the expectation.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
/-- Finite expectation commutes with an arbitrary fixed partial sum. -/
theorem expectation_sum_finset {Ω α : Type*} [Fintype Ω] (P : Ω → ℝ)
    (T : Finset α) (f : α → Ω → ℝ) :
    expectation P (fun x => ∑ a ∈ T, f a x) = ∑ a ∈ T, expectation P (f a) := by
  unfold expectation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- The cell mask chosen in advance by s in the stopped innovation test. -/
def partialStopWeight (T : S → targetList J) (A : ℝ)
    (s : S) (i : Fin k) (x : path J k) (a : Fin J) : ℝ :=
  if a ∈ T s then F.stopWeight A s i x a else 0

theorem partial_stop_weight_predictable (T : S → targetList J) (A : ℝ)
    (s : S) (i : Fin k) (a : Fin J) :
    predictable i.val (fun x => F.partialStopWeight T A s i x a) := by
  by_cases ha : a ∈ T s
  · simpa [partialStopWeight, ha] using F.stop_weight_predictable A s i a
  · simpa [partialStopWeight, ha] using predictable.constant i.val (0 : ℝ)

theorem partial_stop_weight_bound (T : S → targetList J) (A : ℝ)
    (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    0 ≤ F.partialStopWeight T A s i x a ∧ F.partialStopWeight T A s i x a ≤ 1 := by
  by_cases ha : a ∈ T s
  · simpa [partialStopWeight, ha] using F.stop_weight_bound A s i x a
  · simp [partialStopWeight, ha]

theorem partial_stop_weight_budget (T : S → targetList J) (A : ℝ) (hA : 0 ≤ A)
    (s : S) (x : path J k) (a : Fin J) :
    (∑ i, F.partialStopWeight T A s i x a * F.p s i x a) ≤ A := by
  by_cases ha : a ∈ T s
  · simpa [partialStopWeight, ha] using F.stop_weight_budget A hA s x a
  · simpa [partialStopWeight, ha] using hA

theorem partial_stop_weight_innovation (T : S → targetList J) (A : ℝ)
    (s : S) (i : Fin k) (x : path J k) (a : Fin J) :
    F.weightedInnovation (F.partialStopWeight T A) s i x a =
      if a ∈ T s then F.weightedInnovation (F.stopWeight A) s i x a else 0 := by
  by_cases ha : a ∈ T s <;> simp [weightedInnovation, partialStopWeight, ha]

/-- The cross-term identity with the subfamily fixed in advance. -/
theorem subfamily_thinning_identity (T : S → targetList J) (A : ℝ)
    (lam : S → Fin J → ℝ) :
    (∑ s, F.π s * ∑ a ∈ T s, expectation (F.P s)
      (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)) =
      F.weightedResponse (F.partialStopWeight T A) := by
  unfold weightedResponse
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  simp_rw [F.thinning_cell_identity A s]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [expectation_sum]
  calc
    _ = ∑ a ∈ T s, expectation (F.P s) (fun x =>
        F.weightedInnovation (F.partialStopWeight T A) s i x a * F.p s i x a) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [F.partial_stop_weight_innovation, ha, if_true]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro a _ ha
      simp [F.partial_stop_weight_innovation, ha])

/-- F2 on every s-fixed cell subfamily, in the unchanged original field. -/
theorem subfamily_thinning {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (T : S → targetList J)
    {A : ℝ} (hA : 0 < A) (lam : S → Fin J → ℝ) :
    |∑ s, F.π s * ∑ a ∈ T s, expectation (F.P s)
      (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤ F.DV I c A := by
  rw [F.subfamily_thinning_identity]
  have h := F.weighted_dv G (F.partialStopWeight T A) (by norm_num : (0 : ℝ) < 1) hA.le
    (F.partial_stop_weight_predictable T A)
    (fun s j x a _ => F.partial_stop_weight_bound T A s j x a)
    (fun s x a _ => F.partial_stop_weight_budget T A hA.le s x a)
  simpa only [one_mul, DV] using h

/-- F2 with a free test parameter on the fixed subfamily. -/
theorem subfamily_thinning_theta {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (T : S → targetList J)
    {A theta : ℝ} (hA : 0 < A) (lam : S → Fin J → ℝ)
    (htheta : 0 < theta) (hcap : theta ≤ 1 / (c : ℝ)) :
    |∑ s, F.π s * ∑ a ∈ T s, expectation (F.P s)
      (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤
      F.Kbar / theta + theta * c * A * I := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one G.c_pos
  rw [F.subfamily_thinning_identity]
  have h := F.weighted_dv_theta G (F.partialStopWeight T A)
    (by norm_num : (0 : ℝ) ≤ 1) hA.le
    (F.partial_stop_weight_predictable T A)
    (fun s j x a _ => F.partial_stop_weight_bound T A s j x a)
    (fun s x a _ => F.partial_stop_weight_budget T A hA.le s x a) htheta
    (by simpa only [one_mul] using (le_div_iff₀ hc).mp hcap)
  simpa only [one_mul] using h

/-- The stopped error on T, with random stopping selection inside the expectation. -/
def partialStopError (T : S → targetList J) (A L : ℝ) (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * expectation (F.P s) (fun x => ∑ a ∈ T s,
    if a ∈ F.stopCells A s x then (A - 1 - L)^2
    else (F.Lambda s x a - lam s a)^2)

def partialP2 (T : S → targetList J) : ℝ :=
  ∑ s, F.π s * ∑ a ∈ T s, expectation (F.P s) (fun x => N x a * (N x a - 1))

def partialFlambda (T : S → targetList J) (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a ∈ T s, lam s a * expectation (F.P s) (fun x => N x a)

def partialQlambda (T : S → targetList J) (lam : S → Fin J → ℝ) : ℝ :=
  ∑ s, F.π s * ∑ a ∈ T s, (lam s a)^2

/-- The square sum of the original conditional rates on T. -/
def partialS2 (T : S → targetList J) : ℝ :=
  ∑ s, F.π s * ∑ a ∈ T s, expectation (F.P s) (fun x => ∑ i, (F.p s i x a)^2)

theorem partial_s2_le (T : S → targetList J) : F.partialS2 T ≤ F.S2 := by
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (F.π_nonneg s)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro a _ _
  exact expectation_nonneg (F.P_nonneg s) (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem partial_stop_error_eq (T : S → targetList J) (A L : ℝ) (lam : S → Fin J → ℝ) :
    F.partialStopError T A L lam = ∑ s, F.π s * ∑ a ∈ T s,
      expectation (F.P s) (fun x => if a ∈ F.stopCells A s x then (A - 1 - L)^2
        else (F.Lambda s x a - lam s a)^2) := by
  unfold partialStopError
  simp_rw [expectation_sum_finset]

/-- F3 on T; target bounds are needed only on the selected cells. -/
theorem subfamily_stopped_cell_inequality {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (T : S → targetList J)
    {A L : ℝ} (hA0 : 0 < A) (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) :
    F.partialStopError T A L lam ≤ F.partialP2 T - 2 * F.partialFlambda T lam +
      F.partialQlambda T lam + F.partialS2 T + 2 * F.DV I c A := by
  have hsum := Finset.sum_le_sum (s := (univ : Finset S)) (fun s _ =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := T s)
        (fun a ha => F.stopped_cell A L (lam s a) s a
          (hlam0 s a ha) (hlamL s a ha) hA)) (F.π_nonneg s))
  have hleft : (∑ s, F.π s * ∑ a ∈ T s,
      (expectation (F.P s) (fun x => if a ∈ F.stopCells A s x then (A - 1 - L)^2
        else (F.Lambda s x a - lam s a)^2) +
      2 * expectation (F.P s) (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a))) =
      F.partialStopError T A L lam + 2 * (∑ s, F.π s * ∑ a ∈ T s,
        expectation (F.P s) (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)) := by
    rw [F.partial_stop_error_eq]
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hright : (∑ s, F.π s * ∑ a ∈ T s,
      (expectation (F.P s) (fun x => N x a * (N x a - 1)) -
        2 * lam s a * expectation (F.P s) (fun x => N x a) + (lam s a)^2 +
        expectation (F.P s) (fun x => ∑ i, (F.p s i x a)^2))) =
      F.partialP2 T - 2 * F.partialFlambda T lam + F.partialQlambda T lam + F.partialS2 T := by
    unfold partialP2 partialFlambda partialQlambda partialS2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum]
    congr 3
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hleft, hright] at hsum
  have hlow := (abs_le.mp (F.subfamily_thinning G T hA0 lam)).1
  linarith

theorem partial_stop_error_nonneg (T : S → targetList J) (A L : ℝ) (lam : S → Fin J → ℝ) :
    0 ≤ F.partialStopError T A L lam := by
  rw [F.partial_stop_error_eq]
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (F.π_nonneg s)
  apply Finset.sum_nonneg
  intro a _
  apply expectation_nonneg (F.P_nonneg s)
  intro x
  split_ifs <;> exact sq_nonneg _

/-- The collision lower bound on T with its own conditional square error. -/
theorem subfamily_collision_lower_value {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (G : Geometry F I c mStar m) (T : S → targetList J)
    {A L : ℝ} (hA0 : 0 < A) (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, a ∈ T s → 0 ≤ lam s a)
    (hlamL : ∀ s a, a ∈ T s → lam s a ≤ L) (hA : L + 1 < A) :
    2 * F.partialFlambda T lam - F.partialQlambda T lam - F.partialS2 T - 2 * F.DV I c A ≤
      F.partialP2 T := by
  have h := F.subfamily_stopped_cell_inequality G T hA0 lam hlam0 hlamL hA
  have hn := F.partial_stop_error_nonneg T A L lam
  linarith

#print axioms subfamily_thinning
#print axioms subfamily_thinning_theta
#print axioms subfamily_stopped_cell_inequality
#print axioms subfamily_collision_lower_value
end ReadField
end LambertDigits.Probability
