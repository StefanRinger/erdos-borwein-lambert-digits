import LambertDigits.Foundations.Canonical.Foundations_Entropy.EntropyContinuity
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.ProbabilityImports

/-! # Lemma: cross entropy under an arbitrary coupling

The fixed reference parameter `w` is used only under the unconditional
model distribution. No independence assumption is imposed on the joint
distribution of model and remainder.

The finite-alphabet estimate handles an arbitrary discrete source space
and a finite coarse alphabet. Here an arbitrary coarse alphabet is truncated
to finite subsets. Gain on the combined remainder is zero. The finite
entropy bounds control every finite partial sum of the nonnegative gain,
which proves its summability. In particular, a divergent `tsum` is never
used as zero.

The resulting statement does not even need the paper's hypothesis
`H(Z) < ∞`. It is first proved in nats, then transferred to bits with
the explicit factor `log 2`.
-/

open Finset Real
open scoped Classical

noncomputable section

namespace LambertDigits.Foundations.Entropy

open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Finite coarse alphabet: values outside the finite set are combined
into a single dummy value. -/
def recordTruncation {γ : Type*} (F : Finset γ) (e : γ) : Option ↥F :=
  if he : e ∈ F then some ⟨e, he⟩ else none

/-- The dummy value receives zero gain. -/
def gainTruncation {β γ : Type*} (F : Finset γ) (g : β → γ → ℝ)
    (w : β) (e : Option ↥F) : ℝ :=
  match e with
  | none => 0
  | some e => g w e

theorem record_truncation_eq_some {γ : Type*} (F : Finset γ)
    (x : γ) (e : ↥F) : recordTruncation F x = some e ↔ x = (e : γ) := by
  constructor
  · intro h
    unfold recordTruncation at h
    split_ifs at h with hx
    exact congrArg Subtype.val (Option.some.inj h)
  · intro h
    subst x
    simp [recordTruncation, e.property]

theorem gain_truncation_nonneg {β γ : Type*} (F : Finset γ)
    (g : β → γ → ℝ) (hg : ∀ w e, 0 ≤ g w e) (w : β) (e : Option ↥F) :
    0 ≤ gainTruncation F g w e := by
  cases e with
  | none => exact le_refl 0
  | some e => exact hg w e

theorem gain_truncation_record {β γ : Type*} (F : Finset γ)
    (g : β → γ → ℝ) (w : β) {e : γ} (he : e ∈ F) :
    gainTruncation F g w (recordTruncation F e) = g w e := by
  simp [gainTruncation, recordTruncation, he]

/-- Entropy of a finite observation on an actual discrete source. -/
theorem observable_entropy_nat {Ω α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (F : Ω → α) (f : α → β) :
    (finiteObservableSample p hp hs F).H f =
      LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy (weightedPushforward p (fun ω => f (F ω))) := by
  rw [LambertDigits.Digits.Foundation.EntropyTransfer.Sample.H_eq_finiteEntropy]
  congr 1
  funext b
  exact finiteObservableSample_law hp hs F f b

/-- Every nonnegative function of a finite observable is integrable. -/
theorem summable_finite_observed {Ω α : Type*} [Fintype α]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : Summable p)
    (F : Ω → α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    Summable (fun ω => p ω * f (F ω)) := by
  apply Summable.of_nonneg_of_le (fun ω => mul_nonneg (hp ω) (hf (F ω))) _
    (hs.mul_right (∑ a, f a))
  intro ω
  apply mul_le_mul_of_nonneg_left _ (hp ω)
  exact Finset.single_le_sum (fun a _ => hf a) (Finset.mem_univ (F ω))

/-- Finite truncation step: the cost remains solely the entropy of W,
independently of the size of the truncated record set. -/
theorem cross_entropy_truncated_nat
    {Ω X α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (q : X → ℝ) (Z : Ω → X) (W : Ω → β)
    (A : β → X → α) (η : β → X → γ)
    (hmarginal : ∀ x, weightedPushforward p Z x = q x)
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (g : β → γ → ℝ)
    (hatom : ∀ w c e,
      weightedEventMass q {x | A w x = c ∧ η w x = e} ≤
        weightedEventMass q {x | η w x = e} * exp (-g w e))
    (F : Finset γ) :
    (∑' ω, p ω * gainTruncation F g (W ω)
      (recordTruncation F (η (W ω) (Z ω)))) -
      LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy (weightedPushforward p W) ≤
      LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy
        (weightedPushforward p (fun ω => A (W ω) (Z ω))) := by
  have hlocal : ∀ w c e,
      weightedEventMass q {x | A w x = c ∧ recordTruncation F (η w x) = e} ≤
        weightedEventMass q {x | recordTruncation F (η w x) = e} *
          exp (-gainTruncation F g w e) := by
    intro w c e
    cases e with
    | none =>
        simp only [gainTruncation, neg_zero, exp_zero, mul_one]
        exact weightedEventMass_mono hq hsq.summable (fun _ hx => hx.2)
    | some e =>
        simpa only [record_truncation_eq_some, gainTruncation] using hatom w c (e : γ)
  have h := countable_model_entropy_transfer hp hs q Z W A
    (fun w x => recordTruncation F (η w x)) hmarginal hq hsq
    (gainTruncation F g) hlocal
  dsimp only [coupledObservableSample] at h
  rw [finiteObservableSample_expectation, observable_entropy_nat, observable_entropy_nat] at h
  exact h

/-- Full cross-entropy statement in nats. The record type γ may be infinite.
Summability of the expected gain is derived from the atom bound. -/
theorem cross_entropy_nat
    {Ω X α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (q : X → ℝ) (Z : Ω → X) (W : Ω → β)
    (A : β → X → α) (η : β → X → γ)
    (hmarginal : ∀ x, weightedPushforward p Z x = q x)
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (g : β → γ → ℝ) (hg : ∀ w e, 0 ≤ g w e)
    (hatom : ∀ w c e,
      weightedEventMass q {x | A w x = c ∧ η w x = e} ≤
        weightedEventMass q {x | η w x = e} * exp (-g w e)) :
    Summable (fun ω => p ω * g (W ω) (η (W ω) (Z ω))) ∧
      (∑' ω, p ω * g (W ω) (η (W ω) (Z ω))) -
        LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy (weightedPushforward p W) ≤
        LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy
          (weightedPushforward p (fun ω => A (W ω) (Z ω))) := by
  let C := LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy
      (weightedPushforward p (fun ω => A (W ω) (Z ω))) +
    LambertDigits.Digits.Foundation.EntropyTransfer.finiteEntropy (weightedPushforward p W)
  have hnonneg : ∀ ω, 0 ≤ p ω * g (W ω) (η (W ω) (Z ω)) :=
    fun ω => mul_nonneg (hp ω) (hg _ _)
  have hbound : ∀ R : Finset Ω,
      ∑ ω ∈ R, p ω * g (W ω) (η (W ω) (Z ω)) ≤ C := by
    intro R
    let F : Finset γ := R.image (fun ω => η (W ω) (Z ω))
    let obs : Ω → β × Option ↥F := fun ω =>
      (W ω, recordTruncation F (η (W ω) (Z ω)))
    let gain : β × Option ↥F → ℝ := fun a => gainTruncation F g a.1 a.2
    have hgain : ∀ a, 0 ≤ gain a := fun a => gain_truncation_nonneg F g hg a.1 a.2
    have hsum : Summable (fun ω => p ω * gain (obs ω)) :=
      summable_finite_observed hp hs.summable obs gain hgain
    have hfinite := cross_entropy_truncated_nat hp hs q Z W A η
      hmarginal hq hsq g hatom F
    have hle : (∑ ω ∈ R, p ω * gain (obs ω)) ≤
        ∑' ω, p ω * gain (obs ω) :=
      Summable.sum_le_tsum R (fun ω _ => mul_nonneg (hp ω) (hgain (obs ω))) hsum
    have hagree : (∑ ω ∈ R, p ω * g (W ω) (η (W ω) (Z ω))) =
        ∑ ω ∈ R, p ω * gain (obs ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      dsimp only [gain, obs]
      rw [gain_truncation_record F g (W ω) (Finset.mem_image_of_mem _ hω)]
    rw [hagree]
    apply hle.trans
    dsimp only [gain, obs]
    dsimp only [C]
    linarith
  refine ⟨summable_of_sum_le hnonneg hbound, ?_⟩
  have htotal := Real.tsum_le_of_sum_le hnonneg hbound
  dsimp only [C] at htotal
  linarith

/-- The atom rate `2⁻ᵍ` and the rate in nats differ explicitly by `log 2`. -/
theorem two_rpow_neg_eq_exp (g : ℝ) :
    (2 : ℝ) ^ (-g) = exp (-(g * log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Lemma in bits, for arbitrary couplings and in particular countable
model and record spaces. The paper's additional hypothesis `H(Z)<∞`
is unnecessary for this stronger formulation.
-/
theorem cross_entropy_with_remainder
    {Ω X α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (q : X → ℝ) (Z : Ω → X) (W : Ω → β)
    (A : β → X → α) (η : β → X → γ)
    (hmarginal : ∀ x, weightedPushforward p Z x = q x)
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (g : β → γ → ℝ) (hg : ∀ w e, 0 ≤ g w e)
    (hatom : ∀ w c e,
      weightedEventMass q {x | A w x = c ∧ η w x = e} ≤
        weightedEventMass q {x | η w x = e} * (2 : ℝ) ^ (-g w e)) :
    Summable (fun ω => p ω * g (W ω) (η (W ω) (Z ω))) ∧
      (∑' ω, p ω * g (W ω) (η (W ω) (Z ω))) -
        LambertDigits.Averages.finiteEntropy (weightedPushforward p W) ≤
        LambertDigits.Averages.finiteEntropy
          (weightedPushforward p (fun ω => A (W ω) (Z ω))) := by
  have hlog : 0 < log (2 : ℝ) := log_pos one_lt_two
  let gn : β → γ → ℝ := fun w e => g w e * log 2
  have hgn : ∀ w e, 0 ≤ gn w e := fun w e => mul_nonneg (hg w e) hlog.le
  have hlocal : ∀ w c e,
      weightedEventMass q {x | A w x = c ∧ η w x = e} ≤
        weightedEventMass q {x | η w x = e} * exp (-gn w e) := by
    intro w c e
    simpa only [gn, two_rpow_neg_eq_exp] using hatom w c e
  have hnat := cross_entropy_nat hp hs q Z W A η hmarginal hq hsq gn hgn hlocal
  have hscale : (fun ω => p ω * g (W ω) (η (W ω) (Z ω))) =
      fun ω => (p ω * gn (W ω) (η (W ω) (Z ω))) / log 2 := by
    funext ω
    dsimp only [gn]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hlog.ne']
  have hsum : Summable (fun ω => p ω * g (W ω) (η (W ω) (Z ω))) := by
    rw [hscale]
    exact hnat.1.div_const (log 2)
  have hnatSum : (∑' ω, p ω * gn (W ω) (η (W ω) (Z ω))) =
      (∑' ω, p ω * g (W ω) (η (W ω) (Z ω))) * log 2 := by
    simp only [gn, ← mul_assoc, tsum_mul_right]
  refine ⟨hsum, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hnat.2 hlog.le
  rw [hnatSum, sub_div, mul_div_cancel_right₀ _ hlog.ne'] at hdiv
  rw [entropy_bit_eq_nat_div_log_two, entropy_bit_eq_nat_div_log_two]
  exact hdiv

#print axioms cross_entropy_nat
#print axioms two_rpow_neg_eq_exp
#print axioms cross_entropy_with_remainder

end LambertDigits.Foundations.Entropy

set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.cross_entropy_nat
set_option pp.proofs false in
#print LambertDigits.Foundations.Entropy.cross_entropy_with_remainder
