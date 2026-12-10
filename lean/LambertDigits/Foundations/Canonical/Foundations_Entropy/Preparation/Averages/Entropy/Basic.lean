import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-! # Shannon entropy of observables on a finite weighted sample

Every probability law in the paper (the dyadic and logarithmic empirical measures, the
uniform law on an arithmetic progression, the dither noises) is a finitely supported
weighting of a sample space.  A `Sample ι` is such a weighting; an observable is any
function `X: ι → α` into a type with decidable equality.

`S.H X` is the Shannon entropy of the law of `X` in **bits**.  All inequalities are derived
from one source, Gibbs' inequality `gibbs_aux` (i.e. `log x ≤ x - 1`):

* `H_le_logb_card`: `H(X) ≤ log₂ |T|` if `X` takes values in `T`;
* `H_le_of_determined`: `H(X) ≤ H(Y)` if `X` is a function of `Y` on the sample;
* `H_pair_le`: `H(X,Y) ≤ H(Y) + log₂ k` if each fibre of `Y` carries at most
                            `k` values of `X`;
* `H_pi_le_sum`: subadditivity over finitely many coordinates;
* `H_le_binEntropy`: `H(E) ≤ h(p) + p log₂ B` for `E < B` with `p = P(E ≠ 0)`
                            (Fano-type bound without conditional entropy).

Most statements are given multiplied by `log 2` (entropy in nats) to avoid divisions.
-/

open Finset Real

namespace LambertDigits.Averages

/-- A finitely supported probability weighting of `ι`, used in Lemmas.
-/
structure Sample (ι : Type*) where
  /-- The support. -/
  s : Finset ι
  /-- The weights. -/
  w : ι → ℝ
  /-- Probability weights are nonnegative on the support. -/
  w_nonneg : ∀ i ∈ s, 0 ≤ w i
  /-- The total mass is one. -/
  sum_w : ∑ i ∈ s, w i = 1

namespace Sample

variable {ι α β : Type*} [DecidableEq α] [DecidableEq β] (S : Sample ι)

/-- Law of an observable: `P(X = a)`.
-/
noncomputable def law (X : ι → α) (a : α) : ℝ := ∑ i ∈ S.s with X i = a, S.w i

/-- Shannon entropy of `X` in bits.
-/
noncomputable def H (X : ι → α) : ℝ := (∑ a ∈ S.s.image X, negMulLog (S.law X a)) / log 2

/-- The positive conversion factor between bits and nats, used in the relevant section.
-/
theorem log_two_pos' : 0 < log (2 : ℝ) := log_pos one_lt_two

/-- A probability sample has nonempty support (the relevant section).
-/
theorem nonempty : S.s.Nonempty := by
  rcases S.s.eq_empty_or_nonempty with h | h
  · have hs := S.sum_w
    rw [h, sum_empty] at hs
    exact absurd hs (by norm_num)
  · exact h

/-- Every value of the finite law has nonnegative mass (the relevant section).
-/
theorem law_nonneg (X : ι → α) (a : α) : 0 ≤ S.law X a :=
  sum_nonneg fun i hi => S.w_nonneg i (mem_filter.1 hi).1

/-- Every value of the finite law has mass at most one (the relevant section).
-/
theorem law_le_one (X : ι → α) (a : α) : S.law X a ≤ 1 := by
  rw [← S.sum_w]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => S.w_nonneg i hi

/-- An atom's mass is bounded by the mass of its observable fibre (the relevant section).
-/
theorem w_le_law (X : ι → α) {i : ι} (hi : i ∈ S.s) : S.w i ≤ S.law X (X i) :=
  single_le_sum (f := S.w) (fun j hj => S.w_nonneg j (mem_filter.1 hj).1)
    (mem_filter.2 ⟨hi, rfl⟩)

/-- Expectations can be computed from the law.
-/
theorem sum_law_mul (X : ι → α) (g : α → ℝ) :
    ∑ a ∈ S.s.image X, S.law X a * g a = ∑ i ∈ S.s, S.w i * g (X i) := by
  rw [← sum_fiberwise_of_maps_to (s := S.s) (t := S.s.image X) (g := X)
    (fun i hi => mem_image_of_mem X hi) (fun i => S.w i * g (X i))]
  refine sum_congr rfl fun a _ => ?_
  rw [law, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]

/-- The finite law of an observable has total mass one (the relevant section).
-/
theorem sum_law (X : ι → α) : ∑ a ∈ S.s.image X, S.law X a = 1 := by
  have h := S.sum_law_mul X (fun _ => 1)
  simp only [mul_one] at h
  rw [h, S.sum_w]

/-- A fibre of positive mass contains a sample point of positive weight (the relevant section).
-/
theorem exists_of_law_pos (X : ι → α) {a : α} (h : 0 < S.law X a) :
    ∃ i ∈ S.s, X i = a ∧ 0 < S.w i := by
  by_contra hne
  push Not at hne
  have : S.law X a ≤ 0 := sum_nonpos fun i hi => by
    obtain ⟨his, hX⟩ := mem_filter.1 hi
    exact hne i his hX
  linarith

/-- Multiplication by `log 2` converts the entropy to nats (the relevant section).
-/
theorem H_mul_log_two (X : ι → α) :
    S.H X * log 2 = ∑ a ∈ S.s.image X, negMulLog (S.law X a) := by
  unfold H
  exact div_mul_cancel₀ _ log_two_pos'.ne'

/-- Entropy as an expectation: `H(X) log 2 = E[-log P(X = X(i))]`.
-/
theorem H_mul_log_two_eq_sum (X : ι → α) :
    S.H X * log 2 = ∑ i ∈ S.s, S.w i * (-log (S.law X (X i))) := by
  rw [S.H_mul_log_two, ← S.sum_law_mul X (fun a => -log (S.law X a))]
  refine sum_congr rfl fun a _ => ?_
  simp only [negMulLog]
  ring

/-- Finite Shannon entropy is nonnegative.
-/
theorem H_nonneg (X : ι → α) : 0 ≤ S.H X :=
  div_nonneg (sum_nonneg fun a _ => negMulLog_nonneg (S.law_nonneg X a) (S.law_le_one X a))
    log_two_pos'.le

/-- **Gibbs' inequality** on a finite set, used in Lemmas.
Sub-probability comparison weights are allowed.
-/
theorem gibbs_aux {γ : Type*} (T : Finset γ) (p q : γ → ℝ) (hp : ∀ a ∈ T, 0 ≤ p a)
    (hq : ∀ a ∈ T, 0 ≤ q a) (hpq : ∀ a ∈ T, 0 < p a → 0 < q a)
    (hsum : ∑ a ∈ T, q a ≤ ∑ a ∈ T, p a) :
    ∑ a ∈ T, negMulLog (p a) ≤ ∑ a ∈ T, p a * (-log (q a)) := by
  have key : ∀ a ∈ T, negMulLog (p a) - p a * (-log (q a)) ≤ q a - p a := by
    intro a ha
    rcases (hp a ha).eq_or_lt with h0 | hpos
    · rw [← h0]
      simpa using hq a ha
    · have hqpos := hpq a ha hpos
      have hp0 : p a ≠ 0 := hpos.ne'
      have hlog : log (q a / p a) ≤ q a / p a - 1 :=
        log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [log_div hqpos.ne' hp0] at hlog
      have hrw : negMulLog (p a) - p a * (-log (q a)) = p a * (log (q a) - log (p a)) := by
        simp only [negMulLog]
        ring
      have hpq' : p a * (q a / p a - 1) = q a - p a := by
        field_simp
      rw [hrw, ← hpq']
      exact mul_le_mul_of_nonneg_left hlog hpos.le
  have hsum' := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib] at hsum'
  linarith

/-- Gibbs' inequality for an observable against comparison weights `q`.
-/
theorem H_mul_log_two_le (X : ι → α) (q : α → ℝ) (hq : ∀ a ∈ S.s.image X, 0 ≤ q a)
    (hsum : ∑ a ∈ S.s.image X, q a ≤ 1) (hpos : ∀ i ∈ S.s, 0 < S.w i → 0 < q (X i)) :
    S.H X * log 2 ≤ ∑ i ∈ S.s, S.w i * (-log (q (X i))) := by
  rw [S.H_mul_log_two, ← S.sum_law_mul X (fun a => -log (q a))]
  refine gibbs_aux _ _ _ (fun a _ => S.law_nonneg X a) hq ?_ ?_
  · intro a _ hla
    obtain ⟨i, hi, rfl, hwi⟩ := S.exists_of_law_pos X hla
    exact hpos i hi hwi
  · rw [S.sum_law X]
    exact hsum

/-- Maximal entropy: an observable with values in `T` has entropy at most `log₂ |T|`.
-/
theorem H_le_logb_card (X : ι → α) (T : Finset α) (hT : ∀ i ∈ S.s, X i ∈ T) :
    S.H X ≤ logb 2 T.card := by
  have hTne : 0 < T.card := by
    obtain ⟨i, hi⟩ := S.nonempty
    exact card_pos.2 ⟨X i, hT i hi⟩
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hTne
  have h := S.H_mul_log_two_le X (fun _ => 1 / (T.card : ℝ)) (fun _ _ => by positivity) ?_
    (fun _ _ _ => by positivity)
  · have hrhs : ∑ i ∈ S.s, S.w i * (-log (1 / (T.card : ℝ))) = log T.card := by
      rw [← sum_mul, S.sum_w, one_mul, one_div, log_inv, neg_neg]
    rw [hrhs] at h
    rw [logb, le_div_iff₀ log_two_pos']
    exact h
  · calc ∑ a ∈ S.s.image X, 1 / (T.card : ℝ) ≤ ∑ a ∈ T, 1 / (T.card : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun _ _ _ => by positivity)
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          exact hT i hi
      _ = 1 := by
          rw [sum_const, nsmul_eq_mul]
          field_simp

/-- Data processing: if `X` is a function of `Y` on the sample, then `H(X) ≤ H(Y)`.
-/
theorem H_le_of_determined (X : ι → α) (Y : ι → β)
    (h : ∀ i ∈ S.s, ∀ j ∈ S.s, Y j = Y i → X j = X i) : S.H X ≤ S.H Y := by
  have key : S.H X * log 2 ≤ S.H Y * log 2 := by
    rw [S.H_mul_log_two_eq_sum, S.H_mul_log_two_eq_sum]
    refine sum_le_sum fun i hi => ?_
    rcases (S.w_nonneg i hi).eq_or_lt with h0 | hw
    · rw [← h0]
      simp
    · have hY : 0 < S.law Y (Y i) := hw.trans_le (S.w_le_law Y hi)
      have hsub : S.law Y (Y i) ≤ S.law X (X i) := by
        unfold law
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
          (fun j hj _ => S.w_nonneg j (mem_filter.1 hj).1)
        obtain ⟨hjs, hjY⟩ := mem_filter.1 hj
        exact mem_filter.2 ⟨hjs, h i hi j hjs hjY⟩
      have hlog := log_le_log hY hsub
      have hmul := mul_le_mul_of_nonneg_left hlog hw.le
      linarith
  exact le_of_mul_le_mul_right key log_two_pos'

/-- The marginal comparison law for a pair has total mass at most one when each fibre
has at most `k` values.
-/
theorem sum_law_snd_div_le_one (X : ι → α) (Y : ι → β) (k : ℕ) (hkpos : 0 < k)
    (hk : ∀ b, ((S.s.image fun i => (X i, Y i)).filter fun p => p.2 = b).card ≤ k) :
    ∑ p ∈ S.s.image (fun i => (X i, Y i)), S.law Y p.2 / k ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hmaps : ∀ p ∈ S.s.image (fun i => (X i, Y i)), p.2 ∈ S.s.image Y := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    exact mem_image_of_mem Y hi
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ b ∈ S.s.image Y, ∑ p ∈ S.s.image (fun i => (X i, Y i)) with p.2 = b,
          S.law Y p.2 / k
      = ∑ b ∈ S.s.image Y,
          (((S.s.image fun i => (X i, Y i)).filter fun p => p.2 = b).card : ℝ) *
            (S.law Y b / k) := by
        refine sum_congr rfl fun b _ => ?_
        rw [sum_congr rfl (fun p hp => show S.law Y p.2 / k = S.law Y b / k by
          rw [(mem_filter.1 hp).2]), sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ S.s.image Y, (k : ℝ) * (S.law Y b / k) := by
        refine sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk b)
          (div_nonneg (S.law_nonneg Y b) hk'.le)
    _ = ∑ b ∈ S.s.image Y, S.law Y b := by
        refine sum_congr rfl fun b _ => ?_
        field_simp
    _ = 1 := S.sum_law Y

/-- Dividing an observable's law by `k` adds `log k` to its cross entropy.
-/
theorem sum_neg_log_law_div (Y : ι → β) (k : ℕ) (hkpos : 0 < k) :
    ∑ i ∈ S.s, S.w i * (-log (S.law Y (Y i) / k)) =
      S.H Y * log 2 + log k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
  rw [S.H_mul_log_two_eq_sum]
  have hsplit : log (k : ℝ) = ∑ i ∈ S.s, S.w i * log k := by
    rw [← sum_mul, S.sum_w, one_mul]
  rw [hsplit, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rcases (S.w_nonneg i hi).eq_or_lt with h0 | hw
  · rw [← h0]
    simp
  · have hl : 0 < S.law Y (Y i) := hw.trans_le (S.w_le_law Y hi)
    rw [log_div hl.ne' hk'.ne']
    ring

/-- Fibre bound: `H(X,Y) ≤ H(Y) + log₂ k` if every fibre of `Y` carries at most `k`
values of `X` (stated in nats; Lemmas).
-/
theorem H_pair_le (X : ι → α) (Y : ι → β) (k : ℕ)
    (hk : ∀ b, ((S.s.image fun i => (X i, Y i)).filter fun p => p.2 = b).card ≤ k) :
    S.H (fun i => (X i, Y i)) * log 2 ≤ S.H Y * log 2 + log k := by
  obtain ⟨i₀, hi₀⟩ := S.nonempty
  have hkpos : 0 < k := by
    have h1 : 0 < ((S.s.image fun i => (X i, Y i)).filter fun p => p.2 = Y i₀).card :=
      card_pos.2 ⟨(X i₀, Y i₀), mem_filter.2 ⟨mem_image_of_mem _ hi₀, rfl⟩⟩
    exact h1.trans_le (hk _)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
  have h := S.H_mul_log_two_le (fun i => (X i, Y i)) (fun p => S.law Y p.2 / k)
    (fun p _ => div_nonneg (S.law_nonneg Y _) hk'.le)
    (S.sum_law_snd_div_le_one X Y k hkpos hk)
    (fun i hi hw => div_pos (hw.trans_le (S.w_le_law Y hi)) hk')
  rwa [S.sum_neg_log_law_div Y k hkpos] at h

/-- Subadditivity over finitely many coordinates (stated in nats; Lemmas).
-/
theorem H_pi_le_sum {R : ℕ} (E : ι → Fin R → α) :
    S.H E * log 2 ≤ ∑ j : Fin R, S.H (fun i => E i j) * log 2 := by
  have h := S.H_mul_log_two_le E (fun e => ∏ j : Fin R, S.law (fun i => E i j) (e j))
    (fun e _ => prod_nonneg fun j _ => S.law_nonneg _ _) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    simp_rw [S.H_mul_log_two_eq_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rcases (S.w_nonneg i hi).eq_or_lt with h0 | hw
    · rw [← h0]
      simp
    · rw [log_prod (fun j _ => (hw.trans_le (S.w_le_law (fun i' => E i' j) hi)).ne'),
        ← sum_neg_distrib, mul_sum]
  · calc ∑ e ∈ S.s.image E, ∏ j : Fin R, S.law (fun i => E i j) (e j)
        ≤ ∑ e ∈ Fintype.piFinset (fun j : Fin R => S.s.image fun i => E i j),
            ∏ j : Fin R, S.law (fun i => E i j) (e j) := by
          refine sum_le_sum_of_subset_of_nonneg ?_
            (fun e _ _ => prod_nonneg fun j _ => S.law_nonneg _ _)
          intro e he
          obtain ⟨i, hi, rfl⟩ := mem_image.1 he
          exact Fintype.mem_piFinset.2 fun j => mem_image_of_mem (fun i => E i j) hi
      _ = ∏ j : Fin R, ∑ a ∈ S.s.image (fun i => E i j), S.law (fun i => E i j) a :=
          (prod_univ_sum _ _).symm
      _ = 1 := by simp only [S.sum_law, prod_const_one]
  · intro i hi hw
    exact prod_pos fun j _ => hw.trans_le (S.w_le_law (fun i' => E i' j) hi)

/-- Fano-type bound: if `E < B` and `p = P(E ≠ 0)`, then `H(E) log 2 ≤ h(p) + p log B`,
where `h = binEntropy` is the binary entropy in nats.
-/
theorem H_le_binEntropy (E : ι → ℕ) {B : ℕ} (hB : 0 < B) (hE : ∀ i ∈ S.s, E i < B) :
    S.H E * log 2 ≤ binEntropy (∑ i ∈ S.s with ¬E i = 0, S.w i) +
      (∑ i ∈ S.s with ¬E i = 0, S.w i) * log B := by
  set p := ∑ i ∈ S.s with ¬E i = 0, S.w i with hp
  have hsplit : (∑ i ∈ S.s with E i = 0, S.w i) + p = 1 := by
    rw [hp, sum_filter_add_sum_filter_not, S.sum_w]
  have hp0 : 0 ≤ p := sum_nonneg fun i hi => S.w_nonneg i (mem_filter.1 hi).1
  have hq0 : 0 ≤ ∑ i ∈ S.s with E i = 0, S.w i :=
    sum_nonneg fun i hi => S.w_nonneg i (mem_filter.1 hi).1
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  set q : ℕ → ℝ := fun a => if a = 0 then 1 - p else p / B with hqdef
  have hqnn : ∀ a, 0 ≤ q a := by
    intro a
    by_cases ha : a = 0
    · simp only [hqdef, ha, if_true]
      linarith
    · simp only [hqdef, ha, if_false]
      positivity
  have h := S.H_mul_log_two_le E q (fun a _ => hqnn a) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [← sum_filter_add_sum_filter_not S.s (fun i => E i = 0)]
    have h1 : ∑ i ∈ S.s with E i = 0, S.w i * -log (q (E i)) = (1 - p) * -log (1 - p) := by
      rw [sum_congr rfl (fun i hi => show S.w i * -log (q (E i)) = S.w i * -log (1 - p) by
        simp [hqdef, (mem_filter.1 hi).2]), ← sum_mul]
      congr 1
      linarith
    have h2 : ∑ i ∈ S.s with ¬E i = 0, S.w i * -log (q (E i)) = p * -log (p / B) := by
      rw [sum_congr rfl (fun i hi => show S.w i * -log (q (E i)) = S.w i * -log (p / B) by
        simp [hqdef, (mem_filter.1 hi).2]), ← sum_mul]
    rw [h1, h2, binEntropy]
    rcases hp0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [log_div hpos.ne' hB'.ne', log_inv, log_inv]
      ring
  · calc ∑ a ∈ S.s.image E, q a ≤ ∑ a ∈ range B, q a := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hqnn a)
          intro a ha
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          exact mem_range.2 (hE i hi)
      _ = q 0 + ∑ a ∈ (range B).erase 0, q a := (add_sum_erase _ _ (mem_range.2 hB)).symm
      _ ≤ (1 - p) + ∑ a ∈ range B, p / B := by
          have e0 : q 0 = 1 - p := by simp [hqdef]
          have e1 : ∑ a ∈ (range B).erase 0, q a = ∑ a ∈ (range B).erase 0, p / B :=
            sum_congr rfl fun a ha => by simp [hqdef, (mem_erase.1 ha).1]
          rw [e0, e1]
          have : ∑ a ∈ (range B).erase 0, p / B ≤ ∑ a ∈ range B, p / B :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
          linarith
      _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have : (B : ℝ) * (p / B) = p := by field_simp
          linarith
  · intro i hi hw
    by_cases hEi : E i = 0
    · simp only [hqdef, hEi, if_true]
      have : S.w i ≤ ∑ i ∈ S.s with E i = 0, S.w i :=
        single_le_sum (f := S.w) (fun j hj => S.w_nonneg j (mem_filter.1 hj).1)
          (mem_filter.2 ⟨hi, hEi⟩)
      linarith
    · simp only [hqdef, hEi, if_false]
      have : S.w i ≤ p :=
        single_le_sum (f := S.w) (fun j hj => S.w_nonneg j (mem_filter.1 hj).1)
          (mem_filter.2 ⟨hi, hEi⟩)
      exact div_pos (hw.trans_le this) hB'

/-- Entropy written over any finite alphabet containing all values.
-/
theorem H_eq_sum_of_mapsTo (X : ι → α) (T : Finset α) (hT : ∀ i ∈ S.s, X i ∈ T) :
    S.H X = (∑ a ∈ T, negMulLog (S.law X a)) / log 2 := by
  unfold H
  congr 1
  refine sum_subset (fun a ha => ?_) (fun a _ ha => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact hT i hi
  · have hzero : S.law X a = 0 := by
      unfold law
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨his, hX⟩ := mem_filter.1 hi
      exact absurd (mem_image.2 ⟨i, his, hX⟩) ha
    rw [hzero, negMulLog_zero]

/-- Normalize nonnegative weights with positive total mass (empirical laws in the relevant section).
-/
noncomputable def ofWeights (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : 0 < ∑ i ∈ s, w i) : Sample ι where
  s := s
  w := fun i => w i / ∑ j ∈ s, w j
  w_nonneg := fun i hi => div_nonneg (hw i hi) hpos.le
  sum_w := by
    rw [← sum_div]
    exact div_self hpos.ne'

/-- The law of normalized weights is the normalized fibre sum (the relevant section).
-/
theorem ofWeights_law (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : 0 < ∑ i ∈ s, w i) (X : ι → α) (a : α) :
    (ofWeights s w hw hpos).law X a = (∑ i ∈ s with X i = a, w i) / ∑ i ∈ s, w i := by
  simp only [law, ofWeights]
  rw [sum_div]

end Sample

end LambertDigits.Averages
