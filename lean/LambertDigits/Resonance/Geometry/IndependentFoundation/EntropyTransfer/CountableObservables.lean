import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.DiscreteEvents
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CrossEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ModelTransfer

/-!
# Finite observables of genuine countable laws

A finitely supported `Sample` cannot have a full Poisson exponent vector
as its marginal. The correct finite object is the pushforward of the
countable law to the observed code, remainder record and coarse record.
This file constructs that pushforward and proves its normalization,
event laws and arbitrary-coupling entropy inequality from the actual tsums.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset
open scoped Classical
noncomputable section

variable {Ω X α β γ : Type*}

def weightedPushforward (p : Ω → ℝ) (F : Ω → X) (x : X) : ℝ :=
  weightedEventMass p {ω | F ω = x}

theorem hasSum_weightedPushforward {p : Ω → ℝ} {a : ℝ}
    (hs : HasSum p a) (F : Ω → X) : HasSum (weightedPushforward p F) a := by
  have h := hs.tsum_fiberwise F
  have he (x : X) : (∑' b : F ⁻¹' {x}, p b) = weightedPushforward p F x := by
    rw [_root_.tsum_subtype]
    rfl
  simpa only [he] using h

theorem weightedPushforward_indicator_preimage (p : Ω → ℝ) (F : Ω → X) (E : Set X) :
    weightedPushforward ((F ⁻¹' E).indicator p) F = E.indicator (weightedPushforward p F) := by
  funext x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    unfold weightedPushforward weightedEventMass
    apply tsum_congr
    intro ω
    by_cases hω : F ω = x
    · have hm : ω ∈ F ⁻¹' E := by simpa only [Set.mem_preimage, hω] using hx
      simp [Set.indicator, hω, hm]
    · simp [Set.indicator, hω]
  · rw [Set.indicator_of_notMem hx]
    unfold weightedPushforward weightedEventMass
    calc
      _ = ∑' ω : Ω, (0 : ℝ) := by
        apply tsum_congr
        intro ω
        by_cases hω : F ω = x
        · have hm : ω ∉ F ⁻¹' E := by simpa only [Set.mem_preimage, hω] using hx
          simp [Set.indicator, hω, hm]
        · simp [Set.indicator, hω]
      _ = 0 := by simp

theorem weightedEventMass_pushforward {p : Ω → ℝ} (hs : Summable p)
    (F : Ω → X) (E : Set X) :
    weightedEventMass (weightedPushforward p F) E = weightedEventMass p (F ⁻¹' E) := by
  have h := hasSum_weightedPushforward ((hs.indicator (F ⁻¹' E)).hasSum) F
  rw [weightedPushforward_indicator_preimage] at h
  exact h.tsum_eq

theorem weightedEventMass_fintype [Fintype X] [DecidableEq X]
    (p : X → ℝ) (E : Set X) :
    weightedEventMass p E = ∑ x ∈ univ.filter (fun x => x ∈ E), p x := by
  simp only [weightedEventMass, tsum_fintype, sum_filter, Set.indicator_apply]

variable [Fintype α] [DecidableEq α]

def finiteObservableSample (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hs : HasSum p 1) (F : Ω → α) : Sample α where
  s := univ
  w := weightedPushforward p F
  w_nonneg := fun a _ => weightedEventMass_nonneg hp _
  sum_w := by
    simpa only [tsum_fintype] using (hasSum_weightedPushforward hs F).tsum_eq

theorem finiteObservableSample_law {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hs : HasSum p 1) (F : Ω → α) [DecidableEq β] (f : α → β) (b : β) :
    (finiteObservableSample p hp hs F).law f b =
      weightedEventMass p {ω | f (F ω) = b} := by
  change (∑ a ∈ univ.filter (fun a => f a = b), weightedPushforward p F a) = _
  have hfinite := weightedEventMass_fintype (weightedPushforward p F) {a | f a = b}
  simp only [Set.mem_setOf_eq] at hfinite
  rw [← hfinite, weightedEventMass_pushforward hs.summable]
  rfl

theorem finiteObservableSample_expectation {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hs : HasSum p 1) (F : Ω → α) (f : α → ℝ) :
    (finiteObservableSample p hp hs F).expectation f = ∑' ω, p ω * f (F ω) := by
  have hsum : ∀ a ∈ (univ : Finset α),
      Summable (fun ω => ({ω | F ω = a}.indicator p ω) * f a) :=
    fun a _ => (hs.summable.indicator {ω | F ω = a}).mul_right (f a)
  change (∑ a, weightedEventMass p {ω | F ω = a} * f a) = _
  simp only [weightedEventMass, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum hsum]
  apply tsum_congr
  intro ω
  rw [sum_eq_single (F ω)]
  · simp only [Set.indicator_of_mem (show ω ∈ {ω' | F ω' = F ω} from rfl)]
  · intro a _ ha
    rw [Set.indicator_of_notMem (show ω ∉ {ω' | F ω' = a} from fun h => ha h.symm), zero_mul]
  · simp

variable [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

def coupledObservableSample (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1)
    (Z : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ) :
    Sample (α × (β × γ)) :=
  finiteObservableSample p hp hs (fun ω => (code (W ω) (Z ω), (W ω, coarse (W ω) (Z ω))))

/-- The literal joint event is dominated by its fixed-remainder reference
event after dropping only `W=w`. No conditional product law is asserted. -/
theorem countable_joint_atom_le_model {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (q : X → ℝ)
    (Z : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ)
    (hmarginal : ∀ x, weightedPushforward p Z x = q x)
    (c : α) (w : β) (e : γ) :
    weightedEventMass p {ω | code (W ω) (Z ω) = c ∧ W ω = w ∧ coarse (W ω) (Z ω) = e} ≤
      weightedEventMass q {x | code w x = c ∧ coarse w x = e} := by
  have hsub : {ω | code (W ω) (Z ω) = c ∧ W ω = w ∧ coarse (W ω) (Z ω) = e} ⊆
      Z ⁻¹' {x | code w x = c ∧ coarse w x = e} := by
    intro ω hω
    simpa only [Set.mem_preimage, Set.mem_setOf_eq, hω.2.1] using And.intro hω.1 hω.2.2
  apply (weightedEventMass_mono hp hs.summable hsub).trans_eq
  rw [← weightedEventMass_pushforward hs.summable Z]
  exact congrArg (fun r => weightedEventMass r {x | code w x = c ∧ coarse w x = e})
    (funext hmarginal)

/-- Entropy of the actual finite observable pushforward. The raw source may
have infinite support, and both its mask and coarse record may depend on W.
The one remaining input is a local reference event estimate, not a joint or
conditional estimate under the coupled law. -/
theorem countable_model_entropy_transfer {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (q : X → ℝ)
    (Z : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ)
    (hmarginal : ∀ x, weightedPushforward p Z x = q x)
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (score : β → γ → ℝ)
    (hlocal : ∀ w c e,
      weightedEventMass q {x | code w x = c ∧ coarse w x = e} ≤
        weightedEventMass q {x | coarse w x = e} * Real.exp (-score w e)) :
    let S := coupledObservableSample p hp hs Z W code coarse
    S.expectation (fun a => score a.2.1 a.2.2) - S.H (fun a => a.2.1) ≤ S.H Prod.fst := by
  let S := coupledObservableSample p hp hs Z W code coarse
  let Q : β → γ → ℝ := fun w e => weightedEventMass q {x | coarse w x = e}
  have hQ : ∀ w e, 0 ≤ Q w e := fun w e => weightedEventMass_nonneg hq _
  have hrows : ∀ w, ∑ e ∈ S.s.image (fun a => a.2.2), Q w e ≤ 1 := by
    intro w
    calc
      _ ≤ ∑ e : γ, Q w e :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hQ w e)
      _ = 1 := by simpa only [tsum_fintype, Q, weightedPushforward] using
        (hasSum_weightedPushforward hsq (coarse w)).tsum_eq
  have hatom : ∀ c w e,
      S.law (fun a => (a.1, (a.2.1, a.2.2))) (c, (w, e)) ≤
        Q w e * Real.exp (-score w e) := by
    intro c w e
    have he := finiteObservableSample_law hp hs
      (fun ω => (code (W ω) (Z ω), (W ω, coarse (W ω) (Z ω))))
      (fun a => (a.1, (a.2.1, a.2.2))) (c, (w, e))
    change S.law _ _ = _ at he
    rw [he]
    have hset : {ω | (code (W ω) (Z ω), (W ω, coarse (W ω) (Z ω))) = (c, (w, e))} =
        {ω | code (W ω) (Z ω) = c ∧ W ω = w ∧ coarse (W ω) (Z ω) = e} := by
      ext ω
      simp only [Prod.mk.injEq, Set.mem_setOf_eq]
    rw [hset]
    exact (countable_joint_atom_le_model hp hs q Z W code coarse hmarginal c w e).trans
      (hlocal w c e)
  exact S.entropy_ge_expected_score_sub_entropy Prod.fst (fun a => a.2.1)
    (fun a => a.2.2) Q score hQ hrows hatom

end
end LambertDigits.Digits.Foundation.EntropyTransfer
