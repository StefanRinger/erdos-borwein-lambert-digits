import LambertDigits.Probability.Antipinning
import LambertDigits.Probability.StoppedBasis

/-! # The stopped cell inequality (Proposition, F3)

The random set of unstopped cells remains inside the expectation.
The suffix step uses an inequality and retains the nonnegative
factorial suffix term.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField

variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- A current hit is known after the current site. -/
theorem hits_adapted (i : Fin k) (a : Fin J) :
    predictable (α := targetList J) (i.val + 1) (fun x => hits x i a) := by
  intro x y h
  dsimp only
  unfold hits
  rw [h i (Nat.lt_succ_self _)]

/-- The finite test identity for the concrete hit indicator. -/
theorem hits_innovation_test (s : S) (i : Fin k) (a : Fin J)
    (g : path J k → ℝ) (hg : predictable i.val g) :
    expectation (F.P s) (fun x => g x * (hits x i a - F.p s i x a)) = 0 := by
  have ht := innovation_test_null (F.q s) (F.P_nonneg s) i
    (fun _ z => if a ∈ z then (1 : ℝ) else 0)
    (fun z => predictable.constant i.val _) g hg
  have he (x : path J k) :
      (∑ z, conditionalRow (F.P s) (F.q s) i x z *
        (if a ∈ z then (1 : ℝ) else 0)) = F.p s i x a := by
    simp only [p, w, mul_ite, mul_one, mul_zero]
  simpa only [he, hits] using ht

/-- Real hits after a predictable 0/1 mask. -/
def masksHits (active : Fin k → path J k → Prop) (i : Fin k)
    (x : path J k) (a : Fin J) : ℝ :=
  if active i x then hits x i a else 0

/-- The conditional rate after the same mask. -/
def masksRate (s : S) (active : Fin k → path J k → Prop) (i : Fin k)
    (x : path J k) (a : Fin J) : ℝ :=
  if active i x then F.p s i x a else 0

/-- The factorial identity also applies to a predictable retained prefix or suffix. -/
theorem masked_factorial_identity (s : S) (a : Fin J)
    (active : Fin k → path J k → Prop)
    (haktiv : ∀ i, predictable i.val (active i)) (lam : ℝ) :
    expectation (F.P s) (fun x =>
      (∑ i, masksHits active i x a) * ((∑ i, masksHits active i x a) - 1) -
      2 * lam * (∑ i, masksHits active i x a) + lam ^ 2 +
      ∑ i, (F.masksRate s active i x a) ^ 2) =
    expectation (F.P s) (fun x =>
      ((∑ i, F.masksRate s active i x a) - lam) ^ 2 +
      2 * (((∑ i, F.masksRate s active i x a) - lam) *
        ((∑ i, masksHits active i x a) - ∑ i, F.masksRate s active i x a))) := by
  apply factorial_identity (F.P s)
    (fun i x => masksHits active i x a)
    (fun i x => F.masksRate s active i x a)
  · intro i x y hxy
    dsimp only [masksHits]
    have hh : hits x i a = hits y i a := hits_adapted i a x y hxy
    rw [haktiv i x y (hxy.mono (Nat.le_succ _)), hh]
  · intro i x y hxy
    dsimp only [masksRate]
    have hp : F.p s i x a = F.p s i y a := F.p_predictable s i a x y hxy
    rw [haktiv i x y hxy, hp]
  · intro i g hg
    have hp : predictable i.val (fun x => if active i x then g x else 0) := by
      intro x y hxy
      dsimp only
      rw [haktiv i x y hxy, hg x y hxy]
    have ht := F.hits_innovation_test s i a (fun x => if active i x then g x else 0) hp
    convert ht using 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [masksHits, masksRate]
    by_cases hx : active i x <;> simp [hx]
  · intro i x
    dsimp only [masksHits]
    by_cases hx : active i x
    · simpa [hx] using hits_zero_or_one x i a
    · simp [hx]

/-- Equation `eq:inc-factorial` for one cell under the actual law. -/
theorem factorial_cell_identity (s : S) (a : Fin J) (lam : ℝ) :
    expectation (F.P s) (fun x => N x a * (N x a - 1)) -
      2 * lam * expectation (F.P s) (fun x => N x a) + lam ^ 2 +
      expectation (F.P s) (fun x => ∑ i, (F.p s i x a) ^ 2) =
    expectation (F.P s) (fun x => (F.Lambda s x a - lam) ^ 2) +
      2 * expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.M s x a) := by
  have ht := F.masked_factorial_identity s a (fun _ _ => True)
    (fun i => predictable.constant i.val True) lam
  simp only [masksHits, masksRate, if_true] at ht
  have hc : expectation (F.P s) (fun _ => lam ^ 2) = lam ^ 2 :=
    expectation_constant (F.law s) _
  simpa only [N, M, Lambda, expectation_add, expectation_sub, expectation_const_mul, hc] using ht

theorem cumulative_rate_mono (s : S) (x : path J k) (a : Fin J)
    {i j : Fin k} (hij : i ≤ j) :
    F.cumulativeRate s x a i ≤ F.cumulativeRate s x a j := by
  unfold cumulativeRate
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.trans hij⟩
  · intro l _ _
    exact F.p_nonneg s l x a

theorem cumulative_rate_le_lambda (s : S) (x : path J k) (a : Fin J) (i : Fin k) :
    F.cumulativeRate s x a i ≤ F.Lambda s x a := by
  unfold cumulativeRate Lambda
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun l _ _ => F.p_nonneg s l x a)

theorem before_stop_mono (A : ℝ) (s : S) (x : path J k) (a : Fin J)
    {i j : Fin k} (hij : i ≤ j) (hj : F.beforeStop A s x a j) : F.beforeStop A s x a i :=
  (F.cumulative_rate_mono s x a hij).trans hj

theorem to_stop_mono (A : ℝ) (s : S) (x : path J k) (a : Fin J)
    {i j : Fin k} (hij : i ≤ j) (hi : ¬ F.beforeStop A s x a i) :
    ¬ F.beforeStop A s x a j := fun hj => hi (F.before_stop_mono A s x a hij hj)

theorem cumulative_rate_predictable (s : S) (a : Fin J) (i : Fin k) :
    predictable i.val (fun x => F.cumulativeRate s x a i) := by
  apply predictable.sum
  intro j hj
  exact (F.p_predictable s j a).mono (Finset.mem_filter.mp hj).2

theorem before_stop_predictable (A : ℝ) (s : S) (a : Fin J) (i : Fin k) :
    predictable i.val (fun x => F.beforeStop A s x a i) := by
  intro x y h
  have he : F.cumulativeRate s x a i = F.cumulativeRate s y a i :=
    F.cumulative_rate_predictable s a i x y h
  change (F.cumulativeRate s x a i ≤ A) = (F.cumulativeRate s y a i ≤ A)
  rw [he]

theorem to_stop_predictable (A : ℝ) (s : S) (a : Fin J) (i : Fin k) :
    predictable i.val (fun x => ¬ F.beforeStop A s x a i) :=
  (F.before_stop_predictable A s a i).comp Not

theorem lambda_decomposition (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    F.lambdaBefore A s x a + F.lambdaTo A s x a = F.Lambda s x a := by
  unfold lambdaBefore lambdaTo Lambda
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem n_decomposition (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    F.nBefore A s x a + F.nTo A s x a = N x a := by
  unfold nBefore nTo N
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem m_decomposition (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    F.mBefore A s x a + F.mTo A s x a = F.M s x a := by
  unfold mBefore mTo M
  have hn := F.n_decomposition A s x a
  have hl := F.lambda_decomposition A s x a
  linarith

theorem lambda_to_nonneg (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    0 ≤ F.lambdaTo A s x a := by
  unfold lambdaTo
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact F.p_nonneg s i x a

theorem lambda_before_nonneg (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    0 ≤ F.lambdaBefore A s x a := by
  unfold lambdaBefore
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact F.p_nonneg s i x a
  · exact le_rfl

/-- The retained compensator is a prefix sum when a specified step lies in the suffix. -/
theorem lambda_before_before_suffix (A : ℝ) (s : S) (x : path J k) (a : Fin J)
    (i : Fin k) (hi : ¬ F.beforeStop A s x a i) :
    F.lambdaBefore A s x a = ∑ j ∈ univ.filter (fun j : Fin k => j < i),
      if F.beforeStop A s x a j then F.p s j x a else 0 := by
  unfold lambdaBefore
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hjnot
  have hij : i ≤ j := le_of_not_gt (by simpa using hjnot)
  simp [F.to_stop_mono A s x a hij hi]

/-- The product mentioned explicitly in the paper is predictable, although
`lambdaBefore` itself need not be predictable at the current step. -/
theorem lambda_before_suffix_predictable (A : ℝ) (s : S) (a : Fin J)
    (i : Fin k) (lam : ℝ) :
    predictable i.val (fun x =>
      if F.beforeStop A s x a i then 0 else F.lambdaBefore A s x a - lam) := by
  intro x y hxy
  have ha : F.beforeStop A s x a i = F.beforeStop A s y a i :=
    F.before_stop_predictable A s a i x y hxy
  dsimp only
  by_cases hx : F.beforeStop A s x a i
  · have hy : F.beforeStop A s y a i := ha ▸ hx
    simp [hx, hy]
  · have hy : ¬ F.beforeStop A s y a i := by rwa [← ha]
    simp only [hx, hy, if_false]
    rw [F.lambda_before_before_suffix A s x a i hx, F.lambda_before_before_suffix A s y a i hy]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j.val ≤ i.val := le_of_lt (Finset.mem_filter.mp hj).2
    have hp : F.p s j x a = F.p s j y a := F.p_predictable s j a x y (hxy.mono hji)
    have hjactive : F.beforeStop A s x a j = F.beforeStop A s y a j :=
      F.before_stop_predictable A s a j x y (hxy.mono hji)
    rw [hp, hjactive]

theorem lambda_to_zero_of_nonstop (A : ℝ) (s : S) (x : path J k)
    (a : Fin J) (ha : a ∉ F.stopCells A s x) : F.lambdaTo A s x a = 0 := by
  have hla : F.Lambda s x a ≤ A := by simpa [stopCells] using ha
  unfold lambdaTo
  apply Finset.sum_eq_zero
  intro i _
  exact if_pos ((F.cumulative_rate_le_lambda s x a i).trans hla)

theorem n_to_zero_of_nonstop (A : ℝ) (s : S) (x : path J k)
    (a : Fin J) (ha : a ∉ F.stopCells A s x) : F.nTo A s x a = 0 := by
  have hla : F.Lambda s x a ≤ A := by simpa [stopCells] using ha
  unfold nTo
  apply Finset.sum_eq_zero
  intro i _
  exact if_pos ((F.cumulative_rate_le_lambda s x a i).trans hla)

/-- Retained prefix rates never exceed the stopping threshold. -/
theorem lambda_before_le (A : ℝ) (hA : 0 ≤ A) (s : S) (x : path J k) (a : Fin J) :
    F.lambdaBefore A s x a ≤ A := by
  let T : Finset (Fin k) := univ.filter fun i => F.beforeStop A s x a i
  have he : F.lambdaBefore A s x a = ∑ i ∈ T, F.p s i x a := by
    simp only [lambdaBefore, T, Finset.sum_filter]
  rw [he]
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp only [hT, Finset.sum_empty]
    exact hA
  · let j := T.max' hT
    have hj : j ∈ T := Finset.max'_mem T hT
    have hstop : F.cumulativeRate s x a j ≤ A := (Finset.mem_filter.mp hj).2
    apply le_trans _ hstop
    unfold cumulativeRate
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' T i hi⟩
    · intro i _ _
      exact F.p_nonneg s i x a

theorem cumulative_rate_before_plus (s : S) (x : path J k) (a : Fin J) (i : Fin k) :
    F.cumulativeRate s x a i =
      (∑ j ∈ univ.filter (fun j : Fin k => j < i), F.p s j x a) + F.p s i x a := by
  have he : (univ.filter (fun j : Fin k => j ≤ i)).erase i =
      univ.filter (fun j : Fin k => j < i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle⟩
      exact lt_of_le_of_ne hle hne
    · intro h
      exact ⟨ne_of_lt h, h.le⟩
  unfold cumulativeRate
  have hm : i ∈ univ.filter (fun j : Fin k => j ≤ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hs := Finset.sum_erase_add (univ.filter (fun j : Fin k => j ≤ i))
    (fun j => F.p s j x a) hm
  rw [he] at hs
  exact hs.symm

/-- A stopped cell has an actual first excluded site, including when k=0 is allowed. -/
theorem exists_to_stop (A : ℝ) (hA : 0 ≤ A) (s : S) (x : path J k)
    (a : Fin J) (ha : a ∈ F.stopCells A s x) :
    ∃ i, ¬ F.beforeStop A s x a i := by
  have hla : A < F.Lambda s x a := by simpa [stopCells] using ha
  by_contra h
  push Not at h
  cases k with
  | zero =>
    have hzero : F.Lambda s x a = 0 := by simp [Lambda]
    linarith
  | succ n =>
    have hl := h (Fin.last n)
    have htotal : F.cumulativeRate s x a (Fin.last n) = F.Lambda s x a := by
      simp [cumulativeRate, Lambda, Fin.le_last]
    change F.cumulativeRate s x a (Fin.last n) ≤ A at hl
    rw [htotal] at hl
    exact (not_le_of_gt hla) hl

/-- Strict overshoot bound, using the actual conditional rate p_i≤1. -/
theorem lambda_before_gt (A : ℝ) (hA : 0 ≤ A) (s : S) (x : path J k) (a : Fin J)
    (ha : a ∈ F.stopCells A s x) : A - 1 < F.lambdaBefore A s x a := by
  let T : Finset (Fin k) := univ.filter fun i => ¬ F.beforeStop A s x a i
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := F.exists_to_stop A hA s x a ha
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := T.min' hT
  have hi : ¬ F.beforeStop A s x a i := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
  have hbefore (j : Fin k) (hj : j < i) : F.beforeStop A s x a j := by
    by_contra hjnot
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjnot⟩
    exact (not_le_of_gt hj) (Finset.min'_le T j hjT)
  have hprefix : F.lambdaBefore A s x a =
      ∑ j ∈ univ.filter (fun j : Fin k => j < i), F.p s j x a := by
    rw [F.lambda_before_before_suffix A s x a i hi]
    apply Finset.sum_congr rfl
    intro j hj
    exact if_pos (hbefore j (Finset.mem_filter.mp hj).2)
  have hover : A < F.cumulativeRate s x a i := lt_of_not_ge hi
  rw [F.cumulative_rate_before_plus s x a i, ← hprefix] at hover
  have hp := F.p_le_one s i x a
  linarith

/-- On an unstopped cell, all suffix variables are zero. -/
theorem m_to_zero_of_nonstop (A : ℝ) (s : S) (x : path J k)
    (a : Fin J) (ha : a ∉ F.stopCells A s x) : F.mTo A s x a = 0 := by
  simp only [mTo, F.n_to_zero_of_nonstop A s x a ha,
    F.lambda_to_zero_of_nonstop A s x a ha, sub_self]

/-- A suffix count is still an integer-valued count, so its factorial is nonnegative. -/
theorem n_to_factorial_nonneg (A : ℝ) (s : S) (x : path J k) (a : Fin J) :
    0 ≤ F.nTo A s x a * (F.nTo A s x a - 1) := by
  let y : path J k := fun i => if F.beforeStop A s x a i then ∅ else x i
  have he : N y a = F.nTo A s x a := by
    unfold N nTo
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : F.beforeStop A s x a i <;> simp [y, hits, hi]
  rw [← he]
  exact n_factorial_nonneg y a

/-- The crucial predictable suffix test from Proposition.
-/
theorem suffix_orthogonal (A : ℝ) (s : S) (a : Fin J) (lam : ℝ) :
    expectation (F.P s) (fun x => (F.lambdaBefore A s x a - lam) * F.mTo A s x a) = 0 := by
  have he (x : path J k) : (F.lambdaBefore A s x a - lam) * F.mTo A s x a =
      ∑ i, (if F.beforeStop A s x a i then 0 else F.lambdaBefore A s x a - lam) *
        (hits x i a - F.p s i x a) := by
    unfold mTo nTo lambdaTo
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : F.beforeStop A s x a i <;> simp [hi]
  simp only [he, expectation_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact F.hits_innovation_test s i a _ (F.lambda_before_suffix_predictable A s a i lam)

/-- Factorial identity applied to the predictable suffix. -/
theorem suffix_factorial_identity (A : ℝ) (s : S) (a : Fin J) :
    expectation (F.P s) (fun x => F.nTo A s x a * (F.nTo A s x a - 1)) +
      expectation (F.P s) (fun x => ∑ i,
        (if F.beforeStop A s x a i then (0 : ℝ) else F.p s i x a) ^ 2) =
    expectation (F.P s) (fun x => (F.lambdaTo A s x a) ^ 2) +
      2 * expectation (F.P s) (fun x => F.lambdaTo A s x a * F.mTo A s x a) := by
  have ht := F.masked_factorial_identity s a (fun i x => ¬ F.beforeStop A s x a i)
    (F.to_stop_predictable A s a) 0
  have hh (i : Fin k) (x : path J k) :
      masksHits (fun j y => ¬ F.beforeStop A s y a j) i x a =
        (if F.beforeStop A s x a i then 0 else hits x i a) := by
    by_cases hi : F.beforeStop A s x a i <;> simp [masksHits, hi]
  have hr (i : Fin k) (x : path J k) :
      F.masksRate s (fun j y => ¬ F.beforeStop A s y a j) i x a =
        (if F.beforeStop A s x a i then 0 else F.p s i x a) := by
    by_cases hi : F.beforeStop A s x a i <;> simp [masksRate, hi]
  simp only [hh, hr] at ht
  simpa [nTo, lambdaTo, mTo, expectation_add, expectation_const_mul] using ht

/-- This is an inequality: the nonnegative suffix factorial and square-rate
terms are discarded only in the correct direction. -/
theorem suffix_inequality (A : ℝ) (s : S) (a : Fin J) (lam : ℝ) :
    0 ≤ expectation (F.P s) (fun x => (F.lambdaTo A s x a) ^ 2) +
      2 * expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mTo A s x a) := by
  have h0 := expectation_nonneg (F.P_nonneg s) (fun x => F.n_to_factorial_nonneg A s x a)
  have h1 : 0 ≤ expectation (F.P s) (fun x => ∑ i,
      (if F.beforeStop A s x a i then (0 : ℝ) else F.p s i x a) ^ 2) :=
    expectation_nonneg (F.P_nonneg s) (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hfac := F.suffix_factorial_identity A s a
  have he : expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mTo A s x a) =
      expectation (F.P s) (fun x => F.lambdaTo A s x a * F.mTo A s x a) := by
    calc
      expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mTo A s x a) =
        expectation (F.P s) (fun x => (F.lambdaBefore A s x a - lam) * F.mTo A s x a +
          F.lambdaTo A s x a * F.mTo A s x a) := by
        unfold expectation
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        dsimp only
        rw [← F.lambda_decomposition A s x a]
        ring
      _ = _ := by rw [expectation_add, F.suffix_orthogonal A s a lam, zero_add]
  rw [he]
  linarith

/-- Pathwise lower bound for the remaining squared error after the suffix. -/
theorem cell_error_path (A L lam : ℝ) (s : S) (x : path J k) (a : Fin J)
    (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L) (hA : L + 1 < A) :
    (if a ∈ F.stopCells A s x then (A - 1 - L) ^ 2
      else (F.Lambda s x a - lam) ^ 2) ≤
      (F.Lambda s x a - lam) ^ 2 - (F.lambdaTo A s x a) ^ 2 := by
  by_cases ha : a ∈ F.stopCells A s x
  · simp only [ha, if_true]
    have hA0 : 0 ≤ A := by linarith
    have hp := F.lambda_before_gt A hA0 s x a ha
    have hn := F.lambda_to_nonneg A s x a
    have hdec := F.lambda_decomposition A s x a
    have hu : 0 ≤ F.lambdaBefore A s x a - lam := by linarith
    have hut : 0 ≤ (F.lambdaBefore A s x a - lam) - (A - 1 - L) := by linarith
    have hsum : 0 ≤ (F.lambdaBefore A s x a - lam) + (A - 1 - L) := by linarith
    have hprod := mul_nonneg hut hsum
    have hcross := mul_nonneg hu hn
    nlinarith
  · simp only [ha, if_false, F.lambda_to_zero_of_nonstop A s x a ha,
      zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, le_refl]

/-- F3 for a single cell before applying the entropy/DV estimate. -/
theorem stopped_cell (A L lam : ℝ) (s : S) (a : Fin J)
    (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L) (hA : L + 1 < A) :
    expectation (F.P s) (fun x =>
      if a ∈ F.stopCells A s x then (A - 1 - L) ^ 2
        else (F.Lambda s x a - lam) ^ 2) +
      2 * expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mBefore A s x a) ≤
    expectation (F.P s) (fun x => N x a * (N x a - 1)) -
      2 * lam * expectation (F.P s) (fun x => N x a) + lam ^ 2 +
      expectation (F.P s) (fun x => ∑ i, (F.p s i x a) ^ 2) := by
  have hfac := F.factorial_cell_identity s a lam
  have hsuf := F.suffix_inequality A s a lam
  have hbound := expectation_mono (F.P_nonneg s)
    (fun x => F.cell_error_path A L lam s x a hlam0 hlamL hA)
  rw [expectation_sub] at hbound
  have he : expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.M s x a) =
      expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mBefore A s x a) +
      expectation (F.P s) (fun x => (F.Lambda s x a - lam) * F.mTo A s x a) := by
    rw [← expectation_add]
    unfold expectation
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    dsimp only
    rw [← F.m_decomposition A s x a]
    ring
  rw [he] at hfac
  linarith

/-- Rewriting F3's random cell family as a single sum keeps the entire choice
inside the expectation. -/
theorem stop_error_eq (A L : ℝ) (lam : S → Fin J → ℝ) :
    F.stopError A L lam = ∑ s, F.π s * ∑ a,
      expectation (F.P s) (fun x => if a ∈ F.stopCells A s x then (A - 1 - L) ^ 2
        else (F.Lambda s x a - lam s a) ^ 2) := by
  unfold stopError
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  rw [← expectation_sum]
  unfold expectation
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  dsimp only
  have hyes : univ.filter (fun a : Fin J => a ∈ F.stopCells A s x) =
      F.stopCells A s x := by ext a; simp
  have hno : univ.filter (fun a : Fin J => a ∉ F.stopCells A s x) =
      univ \ F.stopCells A s x := by ext a; simp
  rw [Finset.sum_ite, hyes, hno]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem stop_error_nonneg (A L : ℝ) (lam : S → Fin J → ℝ) :
    0 ≤ F.stopError A L lam := by
  rw [F.stop_error_eq]
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (F.π_nonneg s)
  apply Finset.sum_nonneg
  intro a _
  apply expectation_nonneg (F.P_nonneg s)
  intro x
  split_ifs <;> exact sq_nonneg _

/-- Proposition / F3, after initial averaging. The sole unresolved input in
this modular statement is exactly the displayed F2 innovation estimate.
-/
theorem stopped_cell_inequality_lower_f2
    (I c : ℕ) (A L : ℝ) (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A)
    (hF2 : |∑ s, F.π s * ∑ a, expectation (F.P s)
      (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤ F.DV I c A) :
    F.stopError A L lam ≤
      F.P2 - 2 * F.Flambda lam + F.Qlambda lam + F.S2 + 2 * F.DV I c A := by
  have hsum := Finset.sum_le_sum (s := (univ : Finset S)) (fun s _ =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (univ : Finset (Fin J)))
        (fun a _ => F.stopped_cell A L (lam s a) s a (hlam0 s a) (hlamL s a) hA))
      (F.π_nonneg s))
  have hleft : (∑ s, F.π s * ∑ a,
      (expectation (F.P s) (fun x => if a ∈ F.stopCells A s x then (A - 1 - L) ^ 2
        else (F.Lambda s x a - lam s a) ^ 2) +
      2 * expectation (F.P s) (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a))) =
      F.stopError A L lam + 2 * (∑ s, F.π s * ∑ a,
        expectation (F.P s) (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)) := by
    rw [F.stop_error_eq]
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hright : (∑ s, F.π s * ∑ a,
      (expectation (F.P s) (fun x => N x a * (N x a - 1)) -
        2 * lam s a * expectation (F.P s) (fun x => N x a) + (lam s a) ^ 2 +
        expectation (F.P s) (fun x => ∑ i, (F.p s i x a) ^ 2))) =
      F.P2 - 2 * F.Flambda lam + F.Qlambda lam + F.S2 := by
    unfold P2 Flambda Qlambda S2 s2At
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum]
    congr 3
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hleft, hright] at hsum
  have hlow := (abs_le.mp hF2).1
  linarith

/-- F4: dropping the nonnegative stopped-cell error gives the finite collision
lower bound. No upper bound on pairs occurs among the hypotheses. -/
theorem collision_lower_value_lower_f2
    (I c : ℕ) (A L : ℝ) (lam : S → Fin J → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L) (hA : L + 1 < A)
    (hF2 : |∑ s, F.π s * ∑ a, expectation (F.P s)
      (fun x => (F.Lambda s x a - lam s a) * F.mBefore A s x a)| ≤ F.DV I c A) :
    2 * F.Flambda lam - F.Qlambda lam - F.S2 - 2 * F.DV I c A ≤ F.P2 := by
  have hh := F.stopped_cell_inequality_lower_f2 I c A L lam hlam0 hlamL hA hF2
  have hn := F.stop_error_nonneg A L lam
  linarith

end ReadField
end LambertDigits.Probability
