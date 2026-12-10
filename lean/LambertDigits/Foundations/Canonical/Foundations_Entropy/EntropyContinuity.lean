import LambertDigits.Foundations.Canonical.Foundations_Entropy.Entropy
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.ProbabilityImports

/-!
# Dimension-uniform entropy continuity in bits

The explicit maximal coupling is constructed
only for the two laws being compared. Independence of the arithmetic
remainder from the model counts is neither required nor asserted here.
-/

noncomputable section
open Finset Real

namespace LambertDigits.Foundations.Entropy

/-- Entropies in bits and nats differ by exactly the factor `log 2`. -/
theorem entropy_bit_eq_nat_div_log_two {α : Type*} [Fintype α] (p : α → ℝ) :
    LambertDigits.Averages.finiteEntropy p = LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy p / log 2 := rfl

/-- The coarser consequence of the corresponding statement(E2) used in the framework, for any
finite alphabet and in particular for alphabet size varying with the scale.
-/
theorem entropy_e2_coarse {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) {ε : ℝ}
    (htv : LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q ≤ ε) :
    |LambertDigits.Averages.finiteEntropy p - LambertDigits.Averages.finiteEntropy q| ≤
      1 + ε * logb 2 (Fintype.card α) := by
  have hlog : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hc : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α))
  have hn := LambertDigits.Digits.Foundation.EntropyTransfer.abs_finiteEntropy_sub_le_finiteTV p q hp0 hq0 hp hq
  calc
    |LambertDigits.Averages.finiteEntropy p - LambertDigits.Averages.finiteEntropy q|
        = |LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy p - LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy q| /
            log 2 := by
          rw [entropy_bit_eq_nat_div_log_two, entropy_bit_eq_nat_div_log_two,
            ← sub_div, abs_div, abs_of_pos hlog]
    _ ≤ (log 2 + LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q * log (Fintype.card α)) / log 2 :=
      div_le_div_of_nonneg_right hn hlog.le
    _ ≤ (log 2 + ε * log (Fintype.card α)) / log 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right htv (log_nonneg hc))) hlog.le
    _ = 1 + ε * logb 2 (Fintype.card α) := by
      rw [add_div, div_self hlog.ne', logb, mul_div_assoc]

/-- A binary error indicator with error probability at most ε costs
at most `binEntropy ε + ε log A` nats. Here ε is positive and at most 1/2;
the actual error probability may also be zero. -/
theorem erasure_entropy_binary {ι α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample ι) (X Y : ι → α) {ε : ℝ}
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hδ : S.disagreement X Y ≤ ε) :
    S.H (LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode X Y) ≤
      binEntropy ε + ε * log (Fintype.card α) := by
  let q : Option α → ℝ := fun a =>
    match a with
    | none => 1 - ε
    | some _ => ε / (Fintype.card α : ℝ)
  let slope : ℝ := -log ε + log (Fintype.card α) + log (1 - ε)
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hc1 : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α))
  have he1 : 0 < 1 - ε := by linarith
  have hqpos (a : Option α) : 0 < q a := by
    cases a <;> dsimp [q] <;> positivity
  have hqsum : ∑ a : Option α, q a = 1 := by
    rw [univ_option, sum_insertNone]
    simp only [q, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    <;> ring
  have h := S.H_le_crossEntropy (LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode X Y) q
    (fun a _ => (hqpos a).le) ?_ (fun i _ _ => hqpos _) 
  · have hlog (i : ι) :
        -log (q (LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode X Y i)) =
          -log (1 - ε) + if X i = Y i then 0 else slope := by
      by_cases hi : X i = Y i
      · simp [LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode, hi, q]
      · simp only [LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode, hi, ↓reduceIte, q]
        rw [log_div hε.ne' hc.ne']
        dsimp [slope]
        ring
    have hexpect : S.expectation
        (fun i => -log (q (LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode X Y i))) =
          -log (1 - ε) + S.disagreement X Y * slope := by
      unfold LambertDigits.Digits.Foundation.EntropyTransfer.Sample.expectation
      simp_rw [hlog, mul_add]
      rw [sum_add_distrib, ← sum_mul, S.sum_w, one_mul, S.disagreement_eq_sum]
      congr 1
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      by_cases heq : X i = Y i <;> simp [heq]
    rw [hexpect] at h
    have hslope : 0 ≤ slope := by
      have hl := log_le_log hε (by linarith : ε ≤ 1 - ε)
      have hc0 := log_nonneg hc1
      dsimp [slope]
      linarith
    calc
      _ ≤ -log (1 - ε) + S.disagreement X Y * slope := h
      _ ≤ -log (1 - ε) + ε * slope :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hδ hslope)
      _ = _ := by
        unfold binEntropy
        simp only [log_inv]
        dsimp [slope]
        ring
  · calc
      _ ≤ ∑ a : Option α, q a :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _ => (hqpos a).le)
      _ = 1 := hqsum

/-- Symmetric sharp entropy bound for an explicitly specified coupling.
The remainder in an arithmetic representation is not affected. -/
theorem coupled_entropy_binary {ι α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample ι) (X Y : ι → α) {ε : ℝ}
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) (hδ : S.disagreement X Y ≤ ε) :
    |S.H X - S.H Y| ≤ binEntropy ε + ε * log (Fintype.card α) := by
  have hdir (V W : ι → α) (hd : S.disagreement V W ≤ ε) :
      S.H V ≤ S.H W + binEntropy ε + ε * log (Fintype.card α) := by
    have hdet : S.H V ≤ S.H
        (fun i => (W i, LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode V W i)) := by
      apply S.H_le_of_determined
      intro i hi j hj heq
      have hw := congrArg Prod.fst heq
      have he := congrArg Prod.snd heq
      dsimp only at hw he
      rw [← LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode_decode V W j,
        ← LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode_decode V W i, hw, he]
    have hpair := S.H_pair_le W (LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode V W)
    have hcode := erasure_entropy_binary S V W hε hεhalf hd
    linarith
  have hxy := hdir X Y hδ
  have hδ' : S.disagreement Y X ≤ ε := by rwa [S.disagreement_comm Y X]
  have hyx := hdir Y X hδ'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lemma(E2), including binary entropy and the boundary case ε=0.
-/
theorem entropy_E2 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (p q : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) {ε : ℝ}
    (hεhalf : ε ≤ 1 / 2) (htv : LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q ≤ ε) :
    |LambertDigits.Averages.finiteEntropy p - LambertDigits.Averages.finiteEntropy q| ≤
      binEntropy ε / log 2 + ε * logb 2 (Fintype.card α) := by
  have hlog : 0 < log (2 : ℝ) := log_pos one_lt_two
  have htv0 : 0 ≤ LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q :=
    div_nonneg (LambertDigits.Digits.Foundation.EntropyTransfer.finiteL1_nonneg p q) (by norm_num)
  have hε0 : 0 ≤ ε := htv0.trans htv
  rcases hε0.eq_or_lt with he | he
  · have heq : p = q := by
      funext a
      have hl1 : LambertDigits.Digits.Foundation.EntropyTransfer.finiteL1 p q ≤ 0 := by
        have ht : LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV p q ≤ 0 := by simpa only [← he] using htv
        unfold LambertDigits.Digits.Foundation.EntropyTransfer.finiteTV at ht
        linarith
      have ha := LambertDigits.Digits.Foundation.EntropyTransfer.abs_sub_le_finiteL1 p q a
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (ha.trans hl1))
    simp [heq, ← he]
  · let S := LambertDigits.Digits.Foundation.EntropyTransfer.commonPartSample p q hp0 hq0 hp hq
    have hd : S.disagreement Prod.fst Prod.snd ≤ ε :=
      (LambertDigits.Digits.Foundation.EntropyTransfer.commonPartSample_disagreement_le p q hp0 hq0 hp hq).trans htv
    have hh := coupled_entropy_binary S Prod.fst Prod.snd he hεhalf hd
    have hl : S.H Prod.fst = LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy p := by
      rw [S.H_eq_finiteEntropy]
      congr 1
      funext a
      exact LambertDigits.Digits.Foundation.EntropyTransfer.commonPartSample_law_fst p q hp0 hq0 hp hq a
    have hr : S.H Prod.snd = LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy q := by
      rw [S.H_eq_finiteEntropy]
      congr 1
      funext a
      exact LambertDigits.Digits.Foundation.EntropyTransfer.commonPartSample_law_snd p q hp0 hq0 hp hq a
    rw [hl, hr] at hh
    calc
      |LambertDigits.Averages.finiteEntropy p - LambertDigits.Averages.finiteEntropy q|
          = |LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy p - LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy q| /
              log 2 := by
            rw [entropy_bit_eq_nat_div_log_two, entropy_bit_eq_nat_div_log_two,
              ← sub_div, abs_div, abs_of_pos hlog]
      _ ≤ (binEntropy ε + ε * log (Fintype.card α)) / log 2 :=
        div_le_div_of_nonneg_right hh hlog.le
      _ = _ := by rw [add_div, logb, mul_div_assoc]

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_bit_eq_nat_div_log_two
#print axioms LambertDigits.Foundations.Entropy.entropy_bit_eq_nat_div_log_two
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.entropy_E2
#print axioms LambertDigits.Foundations.Entropy.entropy_E2
