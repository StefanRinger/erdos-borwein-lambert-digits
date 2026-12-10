import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SignedAPSeriesNormality
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteArithmeticEntropyTransfer
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableObservables
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupplementEndpoints

/-!
# Signed arithmetic entropy frame for the unchanged MStar series

The framework uses the imported arithmetic and entropy estimates
for series with signed coefficients.
The bridge below keeps the actual positive-index series, signed coefficients,
ordinary digit words and normality definition. No exponential-cell theorem,
local atom estimate or coverage result is asserted here.
-/

namespace LambertDigits.Resonance.Geometry.Converse

open Finset Filter
open scoped Topology
noncomputable section

theorem seriesValue_eq_integerCoefficientSeries (B : ℕ) (g : ℕ → ℤ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B g =
      LambertDigits.Digits.Foundation.EntropyTransfer.integerCoefficientSeries g B := by
  simpa only [LambertDigits.Resonance.ZeroBlocks.seriesValue,
    LambertDigits.Digits.Foundation.EntropyTransfer.integerCoefficientSeries] using
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n))

theorem summable_signedSeries {a B : ℕ} {g : ℕ → ℤ}
    (hB : 2 ≤ B) (hg : LambertDigits.Resonance.ZeroBlocks.IsMStar a g) :
    Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n) :=
  summable_pnat_iff_summable_nat.mp (LambertDigits.Resonance.ZeroBlocks.summable_seriesTerms hB hg)

theorem signedFarTail_eq (B : ℕ) (g : ℕ → ℤ) (n J : ℕ) :
    LambertDigits.Digits.Foundation.EntropyTransfer.signedSeriesFarTail g B n J =
      LambertDigits.Resonance.ZeroBlocks.signedFarTail B g n J := by
  rfl

/-- Literal full-model atoms are sufficient. The original arithmetic sample
and its remainder are retained by the explicit count coupling. -/
theorem actual_entropy_ge_local_atoms
    {Ω X α β γ : Type*} [DecidableEq X]
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample Ω) {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ)
    (A : Ω → α) (hactual : ∀ ω ∈ S.s, A ω = code (W ω) (F ω))
    (score : β → γ → ℝ)
    (hlocal : ∀ w c e,
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass q {x | code w x = c ∧ coarse w x = e} ≤
        LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass q {x | coarse w x = e} *
          Real.exp (-score w e)) :
    let T := LambertDigits.Digits.Foundation.EntropyTransfer.coupledObservableSample (S.referenceCoupling F q)
      (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
      Prod.snd (fun z => W z.1) code coarse
    T.expectation (fun v => score v.2.1 v.2.2) - S.H W -
      (Real.log 2 + LambertDigits.Digits.Foundation.EntropyTransfer.countableTV (S.law F) q *
        Real.log (Fintype.card α)) ≤ S.H A := by
  apply S.actual_entropy_ge_reference_score hq hsq F W code coarse A hactual score
  exact LambertDigits.Digits.Foundation.EntropyTransfer.countable_model_entropy_transfer
    (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
    q Prod.snd (fun z => W z.1) code coarse
    (S.referenceCoupling_reference_marginal hq hsq F) hq hsq score hlocal

/-- The same estimate divided by the actual joint code capacity. The only
coupling loss is the true count-vector TV, with no extra growing factor. -/
theorem actual_deficit_le_local_atoms
    {Ω X α β γ : Type*} [DecidableEq X]
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (S : LambertDigits.Digits.Foundation.EntropyTransfer.Sample Ω) {q : X → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hsq : HasSum q 1)
    (F : Ω → X) (W : Ω → β) (code : β → X → α) (coarse : β → X → γ)
    (A : Ω → α) (hactual : ∀ ω ∈ S.s, A ω = code (W ω) (F ω))
    (score : β → γ → ℝ)
    (hlocal : ∀ w c e,
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass q {x | code w x = c ∧ coarse w x = e} ≤
        LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass q {x | coarse w x = e} *
          Real.exp (-score w e))
    (cap : ℝ) (hcap : 0 < cap) (hlog : Real.log (Fintype.card α) = cap) :
    let T := LambertDigits.Digits.Foundation.EntropyTransfer.coupledObservableSample (S.referenceCoupling F q)
      (S.referenceCoupling_nonneg hq F) (S.referenceCoupling_hasSum hq hsq F)
      Prod.snd (fun z => W z.1) code coarse
    1 - S.H A / cap ≤
      1 - T.expectation (fun v => score v.2.1 v.2.2) / cap + S.H W / cap +
        Real.log 2 / cap + LambertDigits.Digits.Foundation.EntropyTransfer.countableTV (S.law F) q := by
  have h := actual_entropy_ge_local_atoms S hq hsq F W code coarse A hactual score hlocal
  dsimp only at h ⊢
  rw [hlog] at h
  have hd := div_le_div_of_nonneg_right h hcap.le
  simp only [sub_div, add_div, mul_div_cancel_right₀ _ hcap.ne'] at hd
  linarith

/-- The generic signed arithmetic frame, specialized to the exact class
and positive-index series. Applications must derive `htrunc` from actual
local atoms, the explicit count coupling and coverage of those same cells.
-/
theorem isNormal_of_mstar_signedTruncatedEntropy {a B : ℕ}
    (hB : 2 ≤ B) (g : ℕ → ℤ) (hg : LambertDigits.Resonance.ZeroBlocks.IsMStar a g)
    (D L J Q : ℕ → ℕ)
    (hD : ∀ᶠ Y in atTop, 1 ≤ D Y) (hQ : ∀ᶠ Y in atTop, 0 < Q Y)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun Y => (L Y : ℝ) / (Y : ℝ)) atTop (𝓝 0))
    (hrescale : Tendsto (fun Y => (Q Y : ℝ) / ((D Y * Y : ℕ) : ℝ)) atTop (𝓝 0))
    (E : ℕ → ℕ → ℕ → Prop)
    (htail : ∀ᶠ Y in atTop, ∀ s ∈ range (Q Y),
      ∀ n ∈ LambertDigits.Digits.Foundation.Resonant.apClass (D Y * Y) (Q Y) s, ¬ E Y s n →
      ∀ d : ↥(Ioc (D Y / 2) (D Y)),
        |LambertDigits.Digits.Foundation.EntropyTransfer.signedSeriesFarTail g B
          (LambertDigits.Digits.Foundation.EntropyTransfer.ceilIndex d n) (J Y)| < 1 / (B : ℝ) ^ (L Y))
    (hbad : Tendsto (fun Y => LambertDigits.Digits.Foundation.EntropyTransfer.averageAPBadProbability
      (E Y) (D Y * Y) (Q Y)) atTop (𝓝 0))
    (htrunc : Tendsto (fun Y =>
      LambertDigits.Digits.Foundation.EntropyTransfer.averageAPSignedTruncatedCeilingDeficit (by omega : 0 < B)
        g (L Y) (J Y) (D Y) (D Y * Y) (Q Y)) atTop (𝓝 0)) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  rw [seriesValue_eq_integerCoefficientSeries]
  exact LambertDigits.Digits.Foundation.EntropyTransfer.isNormal_of_averageAP_signedTruncatedSeries_entropy
    hB g (summable_signedSeries hB hg) D L J Q hD hQ hL hscale hrescale E
    htail hbad htrunc

#check @LambertDigits.Digits.Foundation.EntropyTransfer.Sample
#check @LambertDigits.Digits.Foundation.EntropyTransfer.Sample.law
#check @LambertDigits.Digits.Foundation.EntropyTransfer.Sample.H
#check @LambertDigits.Digits.Foundation.EntropyTransfer.Sample.expectation
#check @LambertDigits.Digits.Foundation.EntropyTransfer.apSample
#check @LambertDigits.Digits.Foundation.EntropyTransfer.Sample.referenceCoupling
#check @LambertDigits.Digits.Foundation.EntropyTransfer.countable_model_entropy_transfer
#check @LambertDigits.Digits.Foundation.EntropyTransfer.Sample.actual_entropy_ge_reference_score
#check @LambertDigits.Digits.Foundation.EntropyTransfer.isNormal_of_averageAP_signedTruncatedSeries_entropy
#check @isNormal_of_mstar_signedTruncatedEntropy

#print axioms seriesValue_eq_integerCoefficientSeries
#print axioms summable_signedSeries
#print axioms signedFarTail_eq
#print axioms actual_entropy_ge_local_atoms
#print axioms actual_deficit_le_local_atoms
#print axioms isNormal_of_mstar_signedTruncatedEntropy
#print axioms LambertDigits.Digits.Foundation.EntropyTransfer.countable_model_entropy_transfer
#print axioms LambertDigits.Digits.Foundation.EntropyTransfer.Sample.actual_entropy_ge_reference_score

end
end LambertDigits.Resonance.Geometry.Converse
