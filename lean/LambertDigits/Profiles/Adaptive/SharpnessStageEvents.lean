import LambertDigits.Profiles.Adaptive.SharpnessComparison
import LambertDigits.Profiles.Adaptive.SharpnessReference
import LambertDigits.Profiles.Adaptive.SharpnessRootLattice

/-! # Actual stage events supply the finite Weyl comparison hypotheses -/

noncomputable section
open Real Set Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages LambertDigits.Digits.Laws

/-- Paper: rem:profile-window-sharpness (Remark F.34). This is the
literal common stage event with the actual first-q midpoint exceptions removed.
-/
def sharpnessGoodEvent (f : ℕ → ℕ) (E : ℕ → Prop) (radius : ℝ) (q : ℕ) (n : ℕ) : Prop :=
  E n ∧ ¬ ∃ j : Fin q, Sharpness.nearInteger (1 / 2) radius
    (4 * sqrt (f (n + (j.val + 1)) : ℝ))

/-- Paper: rem:profile-window-sharpness (Remark F.34). No independent
resampling is used: the actual good-event loss is bounded on the same source.
-/
theorem sharpnessGoodEventLoss (S : Sample ℕ) (f : ℕ → ℕ) (E : ℕ → Prop)
    (radius : ℝ) (q : ℕ) :
    1 - sampleEvent S (sharpnessGoodEvent f E radius q) ≤
      1 - sampleEvent S E + sampleEvent S (fun n => ∃ j : Fin q,
        Sharpness.nearInteger (1 / 2) radius (4 * sqrt (f (n + (j.val + 1)) : ℝ))) := by
  rw [← sampleEventComplement]
  have he : (fun n => ¬ sharpnessGoodEvent f E radius q n) =
      (fun n => ¬ E n ∨ ∃ j : Fin q, Sharpness.nearInteger (1 / 2) radius
        (4 * sqrt (f (n + (j.val + 1)) : ℝ))) := by
    funext n
    simp only [sharpnessGoodEvent, not_and_or, not_not]
  rw [he]
  have h := sampleEventOr S (fun n => ¬ E n)
    (fun n => ∃ j : Fin q, Sharpness.nearInteger (1 / 2) radius
      (4 * sqrt (f (n + (j.val + 1)) : ℝ)))
  rw [sampleEventComplement] at h
  exact h

/-- Paper: rem:profile-window-sharpness (Remark F.34). The true
midpoint exclusion supplies the exact coefficient agreement on a constant stage.
-/
theorem sharpnessGoodEventAgreement (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    {l r : ℕ} {a : ℤ} {radius : ℝ}
    (hstage : ∀ i, l ≤ i → i < r → A i = a)
    (hradius : ∀ i, l ≤ i → i < r → δ i = radius)
    (f : ℕ → ℕ) (E : ℕ → Prop) {q K : ℕ} (hqK : q ≤ K)
    {n : ℕ} (hgood : sharpnessGoodEvent f E radius q n)
    (hsource : E n → ∀ j, 1 ≤ j → j ≤ K →
      (l : ℝ) ≤ 4 * sqrt (f (n+j) : ℝ) ∧ 4 * sqrt (f (n+j) : ℝ) < r)
    {j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ q) :
    sharpnessCoefficients A δ hδ (f (n+j)) = sharpnessStageCenter A l a +
      a * sharpnessReference (f (n+j)) := by
  have hb := hsource hgood.1 j hj (hjq.trans hqK)
  let y := 4 * sqrt (f (n+j) : ℝ)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hln : l ≤ ⌊y⌋₊ := Nat.le_floor hb.1
  have hnr : ⌊y⌋₊ < r := (Nat.floor_lt hy0).mpr hb.2
  have hnmid : ¬ Sharpness.nearInteger (1 / 2) radius y := by
    intro hmid
    apply hgood.2
    refine ⟨⟨j-1, by omega⟩, ?_⟩
    simpa only [Nat.sub_add_cancel hj] using hmid
  have hout : δ ⌊y⌋₊ ≤ |y - (⌊y⌋₊ : ℝ) - 1 / 2| := by
    rw [hradius _ hln hnr]
    by_contra h
    apply hnmid
    refine ⟨(⌊y⌋₊ : ℤ), ?_⟩
    simpa only [Int.cast_natCast, sub_sub] using (not_le.mp h).le
  have hf := sharpnessStageFloor A δ hδ hsmall hstage hb.1 hb.2 hout
  simpa only [sharpnessCoefficients, sharpnessRootProfile,
    sharpnessReference, sharpnessReferenceReal, y] using hf

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual
stage condition supplies the uniform later coefficient error; no midpoint
exclusion is needed beyond the first q positions.
-/
theorem sharpnessStageCoefficientError (A : ℕ → ℤ) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hsmall : ∀ n, δ n < 1 / 2)
    {l r : ℕ} {a : ℤ} (ha : 1 ≤ a)
    (hstage : ∀ i, l ≤ i → i < r → A i = a)
    (f : ℕ → ℕ) {n j : ℕ}
    (hb : (l : ℝ) ≤ 4 * sqrt (f (n+j) : ℝ) ∧ 4 * sqrt (f (n+j) : ℝ) < r) :
    |(affineErrorCoefficients (sharpnessCoefficients A δ hδ) sharpnessReference
      a (sharpnessStageCenter A l a) (f (n+j)) : ℝ)| ≤ |(a : ℝ)| := by
  have h := sharpnessStageFloorError A δ hδ hsmall ha hstage hb.1 hb.2
  have hr : |(sharpnessCoefficients A δ hδ (f (n+j)) : ℝ) -
      (sharpnessStageCenter A l a : ℝ) - (a : ℝ) * (sharpnessReference (f (n+j)) : ℝ)| ≤
      (a : ℝ) := by
    exact_mod_cast h
  simp only [affineErrorCoefficients, Int.cast_sub, Int.cast_mul]
  exact hr.trans (le_abs_self _)

/-- Paper: rem:profile-window-sharpness (Remark F.34). The finite
Weyl comparison is now instantiated with the constructed coefficients and
the genuine constant-stage event; all coefficient hypotheses are discharged.
-/
theorem sharpnessStageComparison (S : Sample ℕ) (E : ℕ → Prop)
    (A : ℕ → ℤ) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 ≤ A n)
    {C : ℝ} (hC : 0 ≤ C) (hglobal : ∀ n, (A n : ℝ) ≤ n + C)
    {l r : ℕ} {a : ℤ} (ha : 1 ≤ a) {radius : ℝ}
    (hstage : ∀ i, l ≤ i → i < r → A i = a)
    (hradius : ∀ i, l ≤ i → i < r → δ i = radius)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B)
    {q K : ℕ} (hqK : q ≤ K)
    (hsource : ∀ n ∈ S.s, E n → ∀ j, 1 ≤ j → j ≤ K →
      (l : ℝ) ≤ 4 * sqrt (f (n+j) : ℝ) ∧ 4 * sqrt (f (n+j) : ℝ) < r) :
    |‖S.complexMean (fun n => phaseChar (profileOrbit B f (sharpnessCoefficients A δ hδ) n))‖ -
      ‖S.complexMean (fun n => phaseChar ((a : ℝ)*profileOrbit B f sharpnessReference n))‖| ≤
      2*(1-sampleEvent S (sharpnessGoodEvent f E radius q)) + 2*Real.pi*(|(a : ℝ)|/(B : ℝ)^q +
        S.mean (fun n => |Window.profileTail B f (sharpnessCoefficients A δ hδ) n K|) +
        |(a : ℝ)| * S.mean (fun n => |Window.profileTail B f sharpnessReference n K|) +
        |(sharpnessStageCenter A l a : ℝ)|/(B : ℝ)^K) := by
  obtain ⟨N, G, s, hK, _⟩ := sharpnessReferenceData
  obtain ⟨D, hD, hp⟩ := hK.exponentialGrowth
  apply sharpnessWeylComparison S (sharpnessGoodEvent f E radius q) hf
    (by positivity : 0 ≤ 26 + 5*C) hD.le
    (sharpnessCoefficientsExponentialBound A δ hδ hsmall hA hC hglobal)
    hp hB a (sharpnessStageCenter A l a) hqK
  · intro n hn hgood j hj hjq
    exact sharpnessGoodEventAgreement A δ hδ hsmall hstage hradius f E hqK hgood
      (hsource n hn) hj hjq
  · intro n hn hgood j hj hjK
    exact sharpnessStageCoefficientError A δ hδ hsmall ha hstage f
      (hsource n hn hgood.1 j hj hjK)

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessGoodEventAgreement
#print axioms LambertDigits.Profiles.Adaptive.sharpnessStageComparison
