import LambertDigits.Profiles.Adaptive.BoundedProfileData
import LambertDigits.Profiles.Adaptive.ProfileDoubleLimit
import LambertDigits.Profiles.Adaptive.ProfilePhaseTail
import LambertDigits.Profiles.Adaptive.TruncatedProfileCharacteristic
import LambertDigits.Profiles.Adaptive.ProfileWeylReflection
import LambertDigits.Profiles.Adaptive.Assumptions

/-! # The complete bounded-spread obstruction in the root-window class -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
The actual centered arithmetic Weyl mean has a strictly positive limiting
norm, with the genuine bounded-spread centers and Gaussian product.
-/
theorem boundedSpreadPositiveLimit {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (d : BoundedProfileData ψ s) :
    Tendsto (fun i =>
      ‖(Window.sourceSample (shiftedScale (d.centers i) d.shift) (d.scaleLarge i)).complexMean
        (fun n => phaseChar (profileOrbit B f (centeredCoefficients ψ (d.centers i)) n))‖)
      atTop (𝓝 (∏' j : ℕ, ‖gaussianFactor d.profile (gaussianBaseAngle B j) d.shift‖)) := by
  let F : ℕ → ℂ := fun j => gaussianFactor d.profile (gaussianBaseAngle B j) d.shift
  let a : ℕ → ℂ := fun i =>
    (Window.sourceSample (shiftedScale (d.centers i) d.shift) (d.scaleLarge i)).complexMean
      (fun n => phaseChar (profileOrbit B f (centeredCoefficients ψ (d.centers i)) n))
  let trunc : ℕ → ℕ → ℂ := fun r i =>
    (Window.sourceSample (shiftedScale (d.centers i) d.shift) (d.scaleLarge i)).complexMean
      (fun n => phaseChar (profileTruncation B f (centeredCoefficients ψ (d.centers i)) n r))
  let p : ℕ → ℂ := fun r => ∏ j ∈ range r, F j
  have htrunc (r : ℕ) : Tendsto (trunc r) atTop (𝓝 (p r)) := by
    have h := truncatedProfileCharacteristic (r := r) hB hf ψ
      d.centers d.centersTendsto d.centersPositive d.profileMonotone d.stabilizes
      d.shift d.scaleLarge
    change Tendsto (trunc r) atTop (𝓝 (∏ j ∈ range r, F j))
    rw [← Fin.prod_univ_eq_prod_range F r]
    exact h
  obtain ⟨C, hC, herror⟩ := hK.centeredPhaseTail hB hf d.centers d.centersTendsto
    d.bound d.boundNonneg d.spreadBound d.shift d.scaleLarge
  exact doubleLimitProduct hB C a trunc p F (d.gaussianProducts B hB).1
    (fun _ => rfl) htrunc herror

/-- Paper: prop:bounded (Proposition F.33).
Bounded spread along any divergent integer sequence prevents normality
in every integer base at least two, for either factor-counting function.
All analytic, arithmetic, moment, and nonvanishing inputs are proved.
-/
theorem boundedSpreadNonNormality : BoundedSpreadNonNormality := by
  intro f ψ N c Γ s B hf hK hB hs hnormal
  rcases hK.monotoneTail with hm | ha
  · obtain ⟨d⟩ := hK.preparedBoundedProfileData hm hs
    have hp := boundedSpreadPositiveLimit hB hf hK d
    have hz := centeredNormalWeyl hf hK hB hnormal
      (fun i => shiftedScale (d.centers i) d.shift) d.scaleLarge
      (shiftedScaleTendsto d.centersTendsto d.shift) d.centers (1 : ℤ) (by norm_num)
    simp only [Int.cast_one, one_mul] at hz
    exact (ne_of_gt (d.gaussianProducts B hB).2) (tendsto_nhds_unique hp hz)
  · have hm : MonotoneOn (fun k => -ψ k) (Set.Ici N) := by
      intro a ha' b hb hab
      exact neg_le_neg (ha ha' hb hab)
    obtain ⟨d⟩ := hK.neg.preparedBoundedProfileData hm hs
    have hp := boundedSpreadPositiveLimit hB hf hK.neg d
    have hz := negCenteredNormalWeyl hf hK hB hnormal
      (fun i => shiftedScale (d.centers i) d.shift) d.scaleLarge
      (shiftedScaleTendsto d.centersTendsto d.shift) d.centers
    exact (ne_of_gt (d.gaussianProducts B hB).2) (tendsto_nhds_unique hp hz)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.boundedSpreadPositiveLimit
#print axioms LambertDigits.Profiles.Adaptive.boundedSpreadNonNormality
