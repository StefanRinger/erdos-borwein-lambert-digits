import LambertDigits.Foundations.Canonical.Foundations_Entropy.Samples

/-!
# Fano transport with the conditioning observable unchanged

Only the first observable is changed. The error encoding therefore pays
only for its alphabet; the size of the unchanged conditioning observable
does not enter. In particular, that observable may be arbitrarily coupled
to the two observables being compared.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- The same finite probability space in the entropy API using nats. -/
def probeInNat {ι : Type*} (S : LambertDigits.Averages.Sample ι) : LambertDigits.Digits.Foundation.EntropyTransfer.Sample ι where
  s := S.s
  w := S.w
  w_nonneg := S.w_nonneg
  sum_w := S.sum_w

theorem probeInNat_H {ι α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample ι) (X : ι → α) :
    (probeInNat S).H X = S.H X * log 2 := by
  rw [LambertDigits.Averages.Sample.H,
    div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  change (∑ a ∈ S.s.image X, S.law X a * (-log (S.law X a))) =
    ∑ a ∈ S.s.image X, negMulLog (S.law X a)
  simp only [negMulLog, neg_mul, mul_neg]

/-- Conditional Fano transport in nats. The second alphabet is arbitrary;
in particular, its cardinality incurs no cost. -/
theorem conditional_fano_nat {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [DecidableEq β] (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample ι)
    (U U' : ι → α) (V : ι → β) :
    S.H (fun i => (U i, V i)) ≤ S.H (fun i => (U' i, V i)) + log 2 +
      S.disagreement U U' * log (Fintype.card α) := by
  let E := LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode U U'
  have hdet : S.H (fun i => (U i, V i)) ≤
      S.H (fun i => ((U' i, V i), E i)) := by
    apply S.H_le_of_determined
    intro i hi j hj heq
    have hpair := congrArg Prod.fst heq
    have herase := congrArg Prod.snd heq
    have hu := congrArg Prod.fst hpair
    have hv := congrArg Prod.snd hpair
    dsimp only at hu hv herase
    apply Prod.ext
    · have herase' : LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode U U' i =
          LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode U U' j := herase.symm
      rw [← LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode_decode U U' j,
        ← LambertDigits.Digits.Foundation.EntropyTransfer.Sample.erasureCode_decode U U' i, hu, herase']
    · exact hv
  have hpair := S.H_pair_le (fun i => (U' i, V i)) E
  have hcode := S.H_erasureCode_le U U'
  change S.H E ≤ _ at hcode
  linarith

/-- The same statement in bits on the actual finite sample, with
any upper bound on the actual error probability. -/
theorem conditional_fano_bit {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [DecidableEq β] (S : LambertDigits.Averages.Sample ι)
    (U U' : ι → α) (V : ι → β) {δ : ℝ}
    (hδ : (∑ i ∈ S.s with U i ≠ U' i, S.w i) ≤ δ) :
    S.H (fun i => (U i, V i)) ≤ S.H (fun i => (U' i, V i)) + 1 +
      δ * logb 2 (Fintype.card α) := by
  have hlog : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hcard : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α))
  have hnat := conditional_fano_nat (probeInNat S) U U' V
  rw [probeInNat_H, probeInNat_H] at hnat
  have hdis : (probeInNat S).disagreement U U' ≤ δ := hδ
  have hgain := mul_le_mul_of_nonneg_right hdis (log_nonneg hcard)
  have hrhs :
      (S.H (fun i => (U' i, V i)) + 1 + δ * logb 2 (Fintype.card α)) * log 2 =
        S.H (fun i => (U' i, V i)) * log 2 + log 2 + δ * log (Fintype.card α) := by
    rw [add_mul, add_mul, one_mul, logb, mul_assoc, div_mul_cancel₀ _ hlog.ne']
  apply le_of_mul_le_mul_right (a := log 2) _ hlog
  rw [hrhs]
  linarith

/-- Conditional Shannon entropy under arbitrary coupling. The bound costs
`δ log₂|α|`, independently of the conditioning observable's alphabet. -/
theorem conditional_entropy_transport {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [DecidableEq β] (S : LambertDigits.Averages.Sample ι)
    (U U' : ι → α) (V : ι → β) {δ : ℝ}
    (hδ : (∑ i ∈ S.s with U i ≠ U' i, S.w i) ≤ δ) :
    conditionalEntropyBit (samplesMass S) U V ≤
      conditionalEntropyBit (samplesMass S) U' V + 1 + δ * logb 2 (Fintype.card α) := by
  simp only [conditionalEntropyBit, discrete_entropy_bit_sample]
  have h := conditional_fano_bit S U U' V hδ
  linarith

/-- An error event need only contain the disagreements;
its actual probability suffices as input. -/
theorem conditional_entropy_transport_event {ι α β : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [DecidableEq β]
    (S : LambertDigits.Averages.Sample ι) (U U' : ι → α) (V : ι → β)
    (Bad : ι → Prop) (hgood : ∀ i ∈ S.s, ¬Bad i → U i = U' i) {δ : ℝ}
    (hbad : (∑ i ∈ S.s with Bad i, S.w i) ≤ δ) :
    conditionalEntropyBit (samplesMass S) U V ≤
      conditionalEntropyBit (samplesMass S) U' V + 1 + δ * logb 2 (Fintype.card α) := by
  apply conditional_entropy_transport S U U' V
  exact (LambertDigits.Digits.Foundation.EntropyTransfer.Sample.disagreement_le_event
    (probeInNat S) U U' Bad hgood).trans hbad

set_option pp.proofs false in
#print conditional_entropy_transport
#print axioms conditional_entropy_transport
set_option pp.proofs false in
#print conditional_entropy_transport_event
#print axioms conditional_entropy_transport_event

end LambertDigits.Foundations.Entropy
