import LambertDigits.Probability.EndpointConditional
import LambertDigits.Probability.EndpointAnalysis

/-!
# The stopped complex endpoint product

Stopping occurs before the first crossing of an individual bound or
the cumulative norm bound. Only retained steps contain a denominator.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability

variable {α : Type*} [Fintype α] {k : ℕ}

/-- A step is retained only before both first bound crossings. -/
def endpointActive (K : ℝ) (a : Fin k → (Fin k → α) → ℂ)
    (i : Fin k) (x : Fin k → α) : Prop :=
  (∀ j, j ≤ i → ‖a j x‖ ≤ 1 / 2) ∧
    (∑ j ∈ univ.filter (fun j : Fin k => j ≤ i), ‖a j x‖) ≤ K

/-- The denominator is used only in a retained step. -/
def endpointFactor (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (i : Fin k) (x : Fin k → α) : ℂ :=
  if endpointActive K a i x then (1 + g i x) / (1 + a i x) else 1

def endpointPartial (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (n : ℕ) (x : Fin k → α) : ℂ :=
  ∏ i ∈ univ.filter (fun i : Fin k => i.val < n), endpointFactor K g a i x

def endpointGood (K : ℝ) (a : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) : Prop :=
  (∀ i, ‖a i x‖ ≤ 1 / 2) ∧ (∑ i, ‖a i x‖) ≤ K

def endpointEpsilon (a : Fin k → (Fin k → α) → ℂ)
    (b : ℂ) (x : Fin k → α) : ℝ :=
  ‖(∑ i, a i x) - b‖ + ∑ i, ‖a i x‖ ^ 2

theorem endpoint_active_predictable (K : ℝ) (a : Fin k → (Fin k → α) → ℂ)
    (ha : ∀ i, predictable i.val (a i)) (i : Fin k) :
    predictable i.val (endpointActive K a i) := by
  intro x y h
  have haj (j : Fin k) (hj : j ≤ i) : a j x = a j y :=
    ha j x y (h.mono hj)
  have hhalf : (∀ j, j ≤ i → ‖a j x‖ ≤ 1 / 2) ↔
      (∀ j, j ≤ i → ‖a j y‖ ≤ 1 / 2) := by
    constructor
    · intro hx j hj
      rw [← haj j hj]
      exact hx j hj
    · intro hy j hj
      rw [haj j hj]
      exact hy j hj
  have hsum : (∑ j ∈ univ.filter (fun j : Fin k => j ≤ i), ‖a j x‖) =
      ∑ j ∈ univ.filter (fun j : Fin k => j ≤ i), ‖a j y‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [haj j (Finset.mem_filter.mp hj).2]
  unfold endpointActive
  rw [hhalf, hsum]

theorem endpoint_active_mono (K : ℝ) (a : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) {i j : Fin k} (hij : i ≤ j)
    (hj : endpointActive K a j x) : endpointActive K a i x := by
  constructor
  · intro l hl
    exact hj.1 l (hl.trans hij)
  · apply le_trans _ hj.2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans hij⟩
    · intro l _ _
      exact norm_nonneg _

theorem endpoint_good_active (K : ℝ) (a : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) (hx : endpointGood K a x) (i : Fin k) :
    endpointActive K a i x := by
  constructor
  · intro j _
    exact hx.1 j
  · apply le_trans _ hx.2
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => norm_nonneg _)

theorem endpoint_active_budget (K : ℝ) (hK : 0 ≤ K)
    (a : Fin k → (Fin k → α) → ℂ) (x : Fin k → α) :
    (∑ i, if endpointActive K a i x then ‖a i x‖ else 0) ≤ K := by
  let T := univ.filter (fun i : Fin k => endpointActive K a i x)
  have he : (∑ i, if endpointActive K a i x then ‖a i x‖ else 0) =
      ∑ i ∈ T, ‖a i x‖ := by simp only [T, Finset.sum_filter]
  rw [he]
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp only [hT, Finset.sum_empty]
    exact hK
  · let j := T.max' hT
    have hj : j ∈ T := Finset.max'_mem T hT
    have hbudget := (Finset.mem_filter.mp hj).2.2
    apply le_trans _ hbudget
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' T i hi⟩
    · intro i _ _
      exact norm_nonneg _

theorem endpoint_denominator_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 + z ≠ 0 := by
  intro h
  have hz' : z = -1 := by calc
    z = (1 + z) - 1 := by ring
    _ = -1 := by rw [h]; simp
  rw [hz'] at hz
  norm_num at hz

theorem endpoint_factor_adapted (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (hg : ∀ i, predictable (i.val + 1) (g i))
    (ha : ∀ i, predictable i.val (a i)) (i : Fin k) :
    predictable (i.val + 1) (endpointFactor K g a i) := by
  intro x y h
  have hc := endpoint_active_predictable K a ha i x y (h.mono (Nat.le_succ _))
  have hg' := hg i x y h
  have ha' := ha i x y (h.mono (Nat.le_succ _))
  simp only [endpointFactor, hc, hg', ha']

theorem endpoint_partial_predictable (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (hg : ∀ i, predictable (i.val + 1) (g i))
    (ha : ∀ i, predictable i.val (a i)) (n : ℕ) :
    predictable n (endpointPartial K g a n) := by
  intro x y h
  apply Finset.prod_congr rfl
  intro i hi
  exact endpoint_factor_adapted K g a hg ha i x y
    (h.mono (Nat.succ_le_of_lt (Finset.mem_filter.mp hi).2))

@[simp] theorem endpoint_partial_zero (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) : endpointPartial K g a 0 x = 1 := by
  simp [endpointPartial]

theorem endpoint_partial_end (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) : endpointPartial K g a k x = ∏ i, endpointFactor K g a i x := by
  simp [endpointPartial]

theorem endpoint_partial_succ (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (n : ℕ) (hn : n < k) (x : Fin k → α) :
    endpointPartial K g a (n + 1) x =
      endpointPartial K g a n x * endpointFactor K g a ⟨n, hn⟩ x := by
  have hset : univ.filter (fun i : Fin k => i.val < n + 1) =
      insert ⟨n, hn⟩ (univ.filter (fun i : Fin k => i.val < n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi | hi
      · left
        exact Fin.ext hi
      · exact Or.inr hi
    · rintro (hi | hi)
      · subst i
        exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt hi
  unfold endpointPartial
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- The stopped normalized product has mean one under the original path law. -/
theorem endpoint_partial_mean_one {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (hg : ∀ i, predictable (i.val + 1) (g i))
    (ha : ∀ i, predictable i.val (a i))
    (hcond : ∀ i x, P x ≠ 0 → conditionalExpectationC P i.val (g i) x = a i x)
    (n : ℕ) (hn : n ≤ k) : expectationC P (endpointPartial K g a n) = 1 := by
  induction n with
  | zero =>
    change expectationC P (fun x => endpointPartial K g a 0 x) = 1
    simpa only [endpoint_partial_zero] using expectation_c_constant P hP1 (1 : ℂ)
  | succ n ih =>
    have hn' : n < k := Nat.lt_of_succ_le hn
    let i : Fin k := ⟨n, hn'⟩
    let test : (Fin k → α) → ℂ := fun x =>
      endpointPartial K g a n x *
        (if endpointActive K a i x then (1 + a i x)⁻¹ else 0)
    have htest : predictable i.val test := by
      intro x y h
      have ht : endpointPartial K g a n x = endpointPartial K g a n y :=
        endpoint_partial_predictable K g a hg ha n x y h
      have hc := endpoint_active_predictable K a ha i x y h
      have ha' := ha i x y h
      simp only [test, ht, hc, ha']
    have hdiff (x : Fin k → α) :
        endpointPartial K g a (n + 1) x - endpointPartial K g a n x =
          test x * (g i x - a i x) := by
      rw [endpoint_partial_succ K g a n hn']
      change endpointPartial K g a n x * endpointFactor K g a i x -
        endpointPartial K g a n x = test x * (g i x - a i x)
      by_cases hx : endpointActive K a i x
      · have hden := endpoint_denominator_ne_zero (hx.1 i le_rfl)
        simp only [endpointFactor, test, if_pos hx]
        field_simp
        <;> ring
      · simp [endpointFactor, test, hx]
    have he := complex_innovation_test hP i.val (g i) (a i) test htest (hcond i)
    have he' : expectationC P (fun x =>
        endpointPartial K g a (n + 1) x - endpointPartial K g a n x) = 0 := by
      simpa only [hdiff] using he
    rw [expectation_c_sub] at he'
    rw [sub_eq_zero.mp he', ih (Nat.le_of_lt hn')]

/-- On the good set, the full and stopped normalized paths agree. -/
theorem endpoint_good_product (K : ℝ) (g a : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) (hx : endpointGood K a x) :
    (∏ i, (1 + g i x)) = endpointPartial K g a k x * ∏ i, (1 + a i x) := by
  rw [endpoint_partial_end, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := endpoint_good_active K a x hx i
  simp only [endpointFactor, if_pos hi]
  rw [div_mul_cancel₀ _ (endpoint_denominator_ne_zero (hx.1 i))]

theorem endpoint_epsilon_nonneg (a : Fin k → (Fin k → α) → ℂ)
    (b : ℂ) (x : Fin k → α) : 0 ≤ endpointEpsilon a b x := by
  exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))

theorem endpoint_unit_product (g : Fin k → (Fin k → α) → ℂ)
    (x : Fin k → α) (hg : ∀ i, ‖1 + g i x‖ = 1) :
    ‖∏ i, (1 + g i x)‖ = 1 := by
  rw [norm_prod]
  simp only [hg, Finset.prod_const_one]

/-- The norm bound is applied only to the already stopped product. -/
theorem endpoint_partial_norm_le (K : ℝ) (hK : 0 ≤ K)
    (g a : Fin k → (Fin k → α) → ℂ) (x : Fin k → α)
    (hg : ∀ i, ‖1 + g i x‖ = 1) :
    ‖endpointPartial K g a k x‖ ≤ Real.exp (2 * K) := by
  have hf (i : Fin k) : ‖endpointFactor K g a i x‖ ≤
      Real.exp (2 * (if endpointActive K a i x then ‖a i x‖ else 0)) := by
    by_cases hi : endpointActive K a i x
    · simp only [endpointFactor, if_pos hi, div_eq_mul_inv, norm_mul, hg i, one_mul]
      exact norm_inv_one_add_le_exp (hi.1 i le_rfl)
    · simp [endpointFactor, hi]
  calc
    ‖endpointPartial K g a k x‖ = ∏ i, ‖endpointFactor K g a i x‖ := by
      rw [endpoint_partial_end, norm_prod]
    _ ≤ ∏ i, Real.exp (2 * (if endpointActive K a i x then ‖a i x‖ else 0)) :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hf i)
    _ = Real.exp (2 * (∑ i, if endpointActive K a i x then ‖a i x‖ else 0)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 * K) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (endpoint_active_budget K hK a x) (by norm_num))

theorem endpoint_good_error (K : ℝ) (hK : 1 ≤ K)
    (g a : Fin k → (Fin k → α) → ℂ) (b : ℂ) (x : Fin k → α)
    (hg : ∀ i, ‖1 + g i x‖ = 1) (hx : endpointGood K a x) :
    ‖(∏ i, (1 + g i x)) - endpointPartial K g a k x * Complex.exp b‖ ≤
      2 * Real.exp (3 * K + ‖b‖) * min 1 (endpointEpsilon a b x) := by
  have hT := endpoint_partial_norm_le K (by linarith) g a x hg
  have hA := endpoint_product_bound univ (fun i => a i x) b hK
    (fun i _ => hx.1 i) hx.2
  calc
    ‖(∏ i, (1 + g i x)) - endpointPartial K g a k x * Complex.exp b‖ =
        ‖endpointPartial K g a k x‖ * ‖(∏ i, (1 + a i x)) - Complex.exp b‖ := by
      rw [endpoint_good_product K g a x hx, ← mul_sub, norm_mul]
    _ ≤ Real.exp (2 * K) *
        (2 * Real.exp (K + ‖b‖) * min 1 (endpointEpsilon a b x)) :=
      mul_le_mul hT hA (norm_nonneg _) (Real.exp_nonneg _)
    _ = 2 * Real.exp (3 * K + ‖b‖) * min 1 (endpointEpsilon a b x) := by
      rw [show 3 * K + ‖b‖ = 2 * K + (K + ‖b‖) by ring]
      simp only [Real.exp_add]
      ring

theorem endpoint_bad_error (K : ℝ) (hK : 0 ≤ K)
    (g a : Fin k → (Fin k → α) → ℂ) (b : ℂ) (x : Fin k → α)
    (hg : ∀ i, ‖1 + g i x‖ = 1) :
    ‖(∏ i, (1 + g i x)) - endpointPartial K g a k x * Complex.exp b‖ ≤
      1 + Real.exp (2 * K + ‖b‖) := by
  calc
    ‖(∏ i, (1 + g i x)) - endpointPartial K g a k x * Complex.exp b‖ ≤
        ‖∏ i, (1 + g i x)‖ + ‖endpointPartial K g a k x * Complex.exp b‖ :=
      norm_sub_le _ _
    _ = 1 + ‖endpointPartial K g a k x‖ * ‖Complex.exp b‖ := by
      rw [endpoint_unit_product g x hg, norm_mul]
    _ ≤ 1 + Real.exp (2 * K) * Real.exp ‖b‖ := by
      gcongr
      · exact endpoint_partial_norm_le K hK g a x hg
      · exact Complex.norm_exp_le_exp_norm b
    _ = 1 + Real.exp (2 * K + ‖b‖) := by rw [Real.exp_add]

/-- Lemma / F6 with both stopping rules and the explicit paper constants.
The only conditional version assumption is required on the P support.
-/
theorem endpoint_product {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (K : ℝ) (hK : 1 ≤ K) (g a : Fin k → (Fin k → α) → ℂ)
    (hg : ∀ i, predictable (i.val + 1) (g i))
    (ha : ∀ i, predictable i.val (a i))
    (hcond : ∀ i x, P x ≠ 0 → conditionalExpectationC P i.val (g i) x = a i x)
    (hunit : ∀ i x, P x ≠ 0 → ‖1 + g i x‖ = 1) (b : ℂ) :
    ‖expectationC P (fun x => ∏ i, (1 + g i x)) - Complex.exp b‖ ≤
      2 * Real.exp (3 * K + ‖b‖) * expectation P (fun x => min 1 (endpointEpsilon a b x)) +
      (1 + Real.exp (2 * K + ‖b‖)) *
        expectation P (fun x => if endpointGood K a x then 0 else 1) := by
  have hmittel := endpoint_partial_mean_one hP hP1 K g a hg ha hcond k le_rfl
  have he : expectationC P (fun x => ∏ i, (1 + g i x)) - Complex.exp b =
      expectationC P (fun x => (∏ i, (1 + g i x)) -
        endpointPartial K g a k x * Complex.exp b) := by
    rw [expectation_c_sub, expectation_c_mul_const, hmittel, one_mul]
  have hpfad (x : Fin k → α) (hx : P x ≠ 0) :
      ‖(∏ i, (1 + g i x)) - endpointPartial K g a k x * Complex.exp b‖ ≤
        2 * Real.exp (3 * K + ‖b‖) * min 1 (endpointEpsilon a b x) +
        (1 + Real.exp (2 * K + ‖b‖)) * (if endpointGood K a x then 0 else 1) := by
    by_cases hgood : endpointGood K a x
    · simpa only [if_pos hgood, mul_zero, add_zero] using
        endpoint_good_error K hK g a b x (fun i => hunit i x hx) hgood
    · simp only [if_neg hgood, mul_one]
      have hbad := endpoint_bad_error K (by linarith) g a b x (fun i => hunit i x hx)
      have hnon : 0 ≤ 2 * Real.exp (3 * K + ‖b‖) * min 1 (endpointEpsilon a b x) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
          (le_min (by norm_num) (endpoint_epsilon_nonneg a b x))
      linarith
  rw [he]
  apply le_trans (norm_expectation_c_le hP _)
  calc
    expectation P (fun x => ‖(∏ i, (1 + g i x)) -
        endpointPartial K g a k x * Complex.exp b‖) ≤
      expectation P (fun x => 2 * Real.exp (3 * K + ‖b‖) * min 1 (endpointEpsilon a b x) +
        (1 + Real.exp (2 * K + ‖b‖)) * (if endpointGood K a x then 0 else 1)) := by
      apply Finset.sum_le_sum
      intro x _
      dsimp only
      by_cases hx : P x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left (hpfad x hx) (hP x)
    _ = _ := by rw [expectation_add, expectation_const_mul, expectation_const_mul]

end LambertDigits.Probability
