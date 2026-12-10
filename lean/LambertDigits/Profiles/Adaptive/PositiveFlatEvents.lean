import LambertDigits.Profiles.Adaptive.PositiveFlatChangeRate
import LambertDigits.Profiles.Adaptive.PositiveCouplingEvents
import LambertDigits.Profiles.Adaptive.AdaptiveCoupling

/-! # Actual flat correction events on each arithmetic progression -/

noncomputable section
open Filter Real Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: prop:positive (Proposition F.32), the actual good event
where the profile correction is nonzero. The remainder is arbitrary.
-/
def flatChangeEvent (ψ : ℕ → ℤ) (s : ℕ → ℝ) (Y : ℝ)
    (z r : ℕ → ℕ) (n : ℕ) : Prop :=
  |(z n : ℝ)-poissonMean s Y| ≤ flatCountRadius Y ∧
    r n ≤ flatRestBound Y ∧ positiveCorrection ψ (z n+r n) (z n) ≠ 0

/-- Paper: prop:positive (Proposition F.32), the full good-event
nonzero probability is uniformly small on every actual AP source. This
retains arbitrary dependence of the arithmetic remainder on the source.
-/
theorem flatActualChangeBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (B : ℕ) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y)
        (frameworkModulus (dilation s Y)) (offsets B s Y) (primeWindow s Y) a,
      ∀ hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty,
      ∀ j : Offset (offsets B s Y), ∀ r : ℕ → ℕ,
        sampleEvent (Sample.uniformOn
          (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a) hS)
          (flatChangeEvent ψ s Y (fun n => count (offsets B s Y) (primeWindow s Y) n j) r) ≤
          flatChangeRate c Y := by
  filter_upwards [flatJumpCardBoundEventually hK hs,
    flatJumpCostBoundEventually hK hs,poissonAtomScaleEventually hK hs]
      with Y hcard hcost hmean
  intro hflat a C hS j r
  have hmeanEq : mean (primeWindow s Y) = poissonMean s Y := by
    simp only [mean,poissonMean,one_div]
  have hmeanOne : 1 ≤ mean (primeWindow s Y) := by
    rw [hmeanEq]
    exact hmean.1
  have htransfer := C.finiteCounterEvent hS j
    (flatChangeEvent ψ s Y (fun n => count (offsets B s Y) (primeWindow s Y) n j) r)
    (flatJumpCover ψ s Y) hmeanOne (by
      intro n hn
      exact flatCorrectionMemJumpCover ψ s Y hn.1 hn.2.1 hn.2.2)
  rw [hmeanEq] at htransfer
  apply htransfer.trans
  apply le_trans _ (hcost hflat)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity))

/-- Paper: prop:positive (Proposition F.32), a single threshold
works for every source residue, counter coordinate, and dependent remainder
on the flat branch.
-/
theorem flatActualChangeUniformlySmall
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (B : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∀ a : Fin (frameworkModulus (dilation s Y)),
      ∀ C : ArithmeticCoupling (sampleScale s Y) (lambda Y)
        (frameworkModulus (dilation s Y)) (offsets B s Y) (primeWindow s Y) a,
      ∀ hS : (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a).Nonempty,
      ∀ j : Offset (offsets B s Y), ∀ r : ℕ → ℕ,
        sampleEvent (Sample.uniformOn
          (probe (sampleScale s Y) (frameworkModulus (dilation s Y)) a) hS)
          (flatChangeEvent ψ s Y (fun n => count (offsets B s Y) (primeWindow s Y) n j) r) < ε := by
  filter_upwards [flatActualChangeBoundEventually hK hs B,
    (flatChangeRateTendsto c).eventually (gt_mem_nhds hε)] with Y hY hsmall
  intro hflat a C hS j r
  exact (hY hflat a C hS j r).trans_lt hsmall

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatActualChangeBoundEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatActualChangeUniformlySmall
