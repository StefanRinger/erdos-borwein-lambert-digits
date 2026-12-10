import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableArithmeticCoupling
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyFano
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyAlphabet

/-!
# Actual finite-code entropy under a genuine countable coupling

Only the observable alphabet is finite. The original arithmetic point,
the complete reference exponent vector, and their joint law may have
infinite support. We take their literal finite observable pushforward,
prove its disagreement mass exactly, and apply the dimension-uniform
erasure-code estimate. The original arithmetic marginal, including every
remainder observable W, is preserved by the explicit coupling.

The total variation below is the actual count-vector total variation.
No estimate for that arithmetic quantity is asserted in this module.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real
open scoped Classical
noncomputable section

variable {Ω X α β : Type*}
variable [Fintype α] [DecidableEq α]

/-- Entropy depends on the literal finite observable pushforward only. -/
theorem finiteObservableSample_H {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (F : Ω → α)
    [Fintype β] [DecidableEq β] (f : α → β) :
    (finiteObservableSample p hp hs F).H f =
      finiteEntropy (weightedPushforward p (fun ω => f (F ω))) := by
  rw [Sample.H_eq_finiteEntropy]
  congr 1
  funext b
  exact finiteObservableSample_law hp hs F f b

/-- No finite-support substitute is used for the source law. -/
theorem finiteObservableSample_disagreement {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (F G : Ω → α) :
    (finiteObservableSample p hp hs (fun ω => (F ω, G ω))).disagreement
      Prod.fst Prod.snd = weightedEventMass p {ω | F ω ≠ G ω} := by
  change (∑ a ∈ (univ : Finset (α × α)).filter (fun a => a.1 ≠ a.2),
    weightedPushforward p (fun ω => (F ω, G ω)) a) = _
  have hfinite := weightedEventMass_fintype
    (weightedPushforward p (fun ω => (F ω, G ω))) {a : α × α | a.1 ≠ a.2}
  simp only [Set.mem_ofPred_eq] at hfinite
  rw [← hfinite, weightedEventMass_pushforward hs.summable]
  rfl

variable [Nonempty α]

/-- A quantitative entropy comparison for two finite codes on an arbitrary
summable source, with its exact countable disagreement probability. -/
theorem abs_observableEntropy_sub_le_disagreement {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (F G : Ω → α) :
    |finiteEntropy (weightedPushforward p F) -
      finiteEntropy (weightedPushforward p G)| ≤
      log 2 + weightedEventMass p {ω | F ω ≠ G ω} * log (Fintype.card α) := by
  have h := (finiteObservableSample p hp hs (fun ω => (F ω, G ω))).abs_H_sub_le_of_disagreement
    Prod.fst Prod.snd
  rw [finiteObservableSample_H, finiteObservableSample_H,
    finiteObservableSample_disagreement] at h
  exact h

theorem abs_observableEntropy_sub_le_event {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hs : HasSum p 1) (F G : Ω → α) (E : Set Ω)
    (hagree : ∀ ω, ω ∉ E → F ω = G ω) :
    |finiteEntropy (weightedPushforward p F) -
      finiteEntropy (weightedPushforward p G)| ≤
      log 2 + weightedEventMass p E * log (Fintype.card α) := by
  have hsub : {ω | F ω ≠ G ω} ⊆ E := by
    intro ω hω
    by_contra hE
    exact hω (hagree ω hE)
  have he := weightedEventMass_mono hp hs.summable hsub
  have hc : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α))
  exact (abs_observableEntropy_sub_le_disagreement hp hs F G).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (log_nonneg hc)))

/-- The frozen remainder can depend arbitrarily on the original arithmetic
point. Its joint dependence with the complete reference source is retained.
The only error paid is the actual count-vector coupling mismatch. -/
theorem arithmeticCoupling_code_entropy_transfer {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X)
    (W : Ω → β) (code : β → X → α) :
    |finiteEntropy (weightedPushforward p (fun ω => code (W ω) (F ω))) -
      finiteEntropy (weightedPushforward (arithmeticCoupling p F q)
        (fun z => code (W z.1) z.2))| ≤
      log 2 + countableTV (weightedPushforward p F) q * log (Fintype.card α) := by
  have hJ0 := arithmeticCoupling_nonneg hp hq hsp F
  have hJ := arithmeticCoupling_hasSum hp hq hsp hsq F
  have h := abs_observableEntropy_sub_le_event hJ0 hJ
    (fun z => code (W z.1) (F z.1)) (fun z => code (W z.1) z.2)
    {z | F z.1 ≠ z.2} (by
      intro z hz
      have he : F z.1 = z.2 := by simpa only [Set.mem_setOf_eq, not_not] using hz
      rw [he])
  have horig : weightedPushforward (arithmeticCoupling p F q)
      (fun z => code (W z.1) (F z.1)) =
      weightedPushforward p (fun ω => code (W ω) (F ω)) := by
    funext a
    exact arithmeticCoupling_preserves_observable hp hq hsp hsq F
      (fun ω => code (W ω) (F ω)) a
  rw [horig] at h
  have hc : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos : 0 < Fintype.card α))
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (arithmeticCoupling_mismatch_le_TV hp hq hsp hsq F) (log_nonneg hc)))

/-- A separately defined actual arithmetic code is connected by a literal
pointwise identity, rather than by an entropy or conditional-law premise. -/
theorem actual_code_entropy_ge_coupled_model {p : Ω → ℝ} {q : X → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ x, 0 ≤ q x)
    (hsp : HasSum p 1) (hsq : HasSum q 1) (F : Ω → X)
    (W : Ω → β) (code : β → X → α) (A : Ω → α)
    (hactual : ∀ ω, A ω = code (W ω) (F ω)) :
    finiteEntropy (weightedPushforward (arithmeticCoupling p F q)
      (fun z => code (W z.1) z.2)) -
        (log 2 + countableTV (weightedPushforward p F) q * log (Fintype.card α)) ≤
      finiteEntropy (weightedPushforward p A) := by
  have h := (abs_le.mp (arithmeticCoupling_code_entropy_transfer
    hp hq hsp hsq F W code)).1
  have he : A = fun ω => code (W ω) (F ω) := funext hactual
  rw [he]
  linarith

end
end LambertDigits.Digits.Foundation.EntropyTransfer
