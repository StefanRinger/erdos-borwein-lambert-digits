import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteArithmeticPoissonCoupling
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableCodeEntropyTransfer

/-!
# Entropy transfer back to the unchanged finite arithmetic sample

The reference model is evaluated under the explicit countable coupling.
The left side is the entropy of the original finite arithmetic sample,
and the remainder entropy is exactly its original entropy as well.
Code identities need hold only on the actual sample support. The loss
is `log 2 + TV * log |alphabet|`, so normalization by the joint word
capacity removes every growing-alphabet factor from the TV error.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real
open scoped Classical
noncomputable section

namespace Sample

variable {Ω X α β γ : Type*} [DecidableEq X]
variable [Fintype α] [DecidableEq α] [Nonempty α]
variable (S : Sample Ω)

theorem referenceCoupling_code_entropy_transfer {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) :
    |S.H (fun ω => code (W ω) (F ω)) -
      finiteEntropy (weightedPushforward (S.referenceCoupling F q)
        (fun z => code (W z.1) z.2))| ≤
      log 2 + countableTV (S.law F) q * log (Fintype.card α) := by
  have h := arithmeticCoupling_code_entropy_transfer S.countableWeight_nonneg hq
    S.countableWeight_hasSum hsq F W code
  rw [funext (S.weightedPushforward_countableWeight F),
    funext (S.weightedPushforward_countableWeight (fun ω => code (W ω) (F ω)))] at h
  rw [S.H_eq_finiteEntropy]
  exact h

/-- The actual code can be specified separately; no equality is required
at points outside the finite original sample. -/
theorem actual_code_entropy_ge_reference_model {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) (A : Ω → α)
    (hactual : ∀ ω ∈ S.s, A ω = code (W ω) (F ω)) :
    finiteEntropy (weightedPushforward (S.referenceCoupling F q)
      (fun z => code (W z.1) z.2)) -
        (log 2 + countableTV (S.law F) q * log (Fintype.card α)) ≤ S.H A := by
  have h := (abs_le.mp (S.referenceCoupling_code_entropy_transfer hq hsq F W code)).1
  rw [S.H_congr A (fun ω => code (W ω) (F ω)) hactual]
  linarith

/-- This cost is the entropy of the original W, even though W and the
full reference source are generally dependent under the coupling. -/
theorem referenceCoupling_original_entropy [Fintype β] [DecidableEq β]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) :
    finiteEntropy (weightedPushforward (S.referenceCoupling F q)
      (fun z => W z.1)) = S.H W := by
  rw [S.H_eq_finiteEntropy]
  congr 1
  exact funext (S.referenceCoupling_original_observable hq hsq F W)

/-- Exact entropy identities for the finite joint code/remainder/record
sample consumed by the concrete masked power-sum theorem. -/
theorem referenceCoupling_observable_entropies
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ) :
    let T := coupledObservableSample (S.referenceCoupling F q)
      (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
      Prod.snd (fun z => W z.1) code coarse
    T.H Prod.fst = finiteEntropy (weightedPushforward (S.referenceCoupling F q)
        (fun z => code (W z.1) z.2)) ∧
      T.H (fun a => a.2.1) = S.H W := by
  dsimp only
  constructor
  · exact finiteObservableSample_H _ _ _ _
  · rw [coupledObservableSample, finiteObservableSample_H]
    exact S.referenceCoupling_original_entropy hq hsq F W

/-- Capacity normalization is exact. In an application, cap is the log
cardinality of the actual joint alphabet, which may vary with scale. -/
theorem referenceCoupling_normalized_deficit_le {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) (A : Ω → α)
    (hactual : ∀ ω ∈ S.s, A ω = code (W ω) (F ω))
    (cap : ℝ) (hcap : 0 < cap) (hlog : log (Fintype.card α) = cap) :
    1 - S.H A / cap ≤
      1 - finiteEntropy (weightedPushforward (S.referenceCoupling F q)
        (fun z => code (W z.1) z.2)) / cap +
        log 2 / cap + countableTV (S.law F) q := by
  have h := S.actual_code_entropy_ge_reference_model hq hsq F W code A hactual
  rw [hlog] at h
  have hd := div_le_div_of_nonneg_right h hcap.le
  rw [sub_div, add_div, mul_div_cancel_right₀ _ hcap.ne'] at hd
  linarith

/-- The score inequality is obtained separately from actual atoms; this
adapter only changes from the coupled finite observations back to the
original arithmetic sample, paying its true count-vector TV. -/
theorem actual_entropy_ge_reference_score
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ)
    (A : Ω → α) (hactual : ∀ ω ∈ S.s, A ω = code (W ω) (F ω))
    (score : β → γ → ℝ)
    (hscore :
      let T := coupledObservableSample (S.referenceCoupling F q)
        (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
        Prod.snd (fun z => W z.1) code coarse
      T.expectation (fun a => score a.2.1 a.2.2) - T.H (fun a => a.2.1) ≤ T.H Prod.fst) :
    let T := coupledObservableSample (S.referenceCoupling F q)
      (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
      Prod.snd (fun z => W z.1) code coarse
    T.expectation (fun a => score a.2.1 a.2.2) - S.H W -
      (log 2 + countableTV (S.law F) q * log (Fintype.card α)) ≤ S.H A := by
  dsimp only at hscore ⊢
  have he := S.referenceCoupling_observable_entropies hq hsq F W code coarse
  dsimp only at he
  rw [he.1, he.2] at hscore
  have hc := S.actual_code_entropy_ge_reference_model hq hsq F W code A hactual
  linarith

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
