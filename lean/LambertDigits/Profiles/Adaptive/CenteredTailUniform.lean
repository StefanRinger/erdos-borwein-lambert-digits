import LambertDigits.Profiles.Adaptive.CenteredTailLimit
import LambertDigits.Profiles.Adaptive.ProfileTailAlgebra
import LambertDigits.Profiles.Adaptive.CenteredProfileMoment
import LambertDigits.Profiles.Adaptive.ArithmeticGaussian

/-! # The uniform full centered tail on the genuine common event -/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3.
For every fixed cutoff r, the complete actual tail is bounded by M B^(-r)
and an arbitrarily small error. The input moment is supplied by the
proved centeredProfileMomentEventually theorem in the next adapter.
-/
theorem centeredTailUniform {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (t ρ M : ℝ) (hM : 0 ≤ M) (hY : ∀ i, 2 ≤ shiftedScale (v i) t)
    (hmoment : ∀ᶠ i : ℕ in atTop,
      ∀ j : Offset (Window.offsets B (shiftedScale (v i) t)),
        (Window.sourceSample (shiftedScale (v i) t) (hY i)).mean (fun n =>
          if Window.commonEvent B f ρ (shiftedScale (v i) t) n then
            |(ψ (f (n + j.val)) : ℝ) - (ψ (v i) : ℝ)| else 0) ≤ M)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      (Window.sourceSample (shiftedScale (v i) t) (hY i)).mean (fun n =>
        if Window.commonEvent B f ρ (shiftedScale (v i) t) n then
          |Window.profileTail B f (centeredCoefficients ψ (v i)) n r| else 0) ≤
        ε + M / (B : ℝ) ^ r := by
  have hYtop := shiftedScaleTendsto hv t
  filter_upwards [hmoment,
    (centeredFarTailTendsto hf hK hB hv t hY).eventually_lt_const hε,
    hYtop.eventually (fixedOffsetsEventually hB r)] with i hmoment hfar hrK
  let Y := shiftedScale (v i) t
  let S := Window.sourceSample Y (hY i)
  let E := Window.commonEvent B f ρ Y
  let ψc := centeredCoefficients ψ (v i)
  obtain ⟨C, hC, hψc⟩ := (hK.centered (v i)).exponentialGrowth
  have hs : ∀ n ∈ S.s,
      Summable (fun j : ℕ => (ψc (f (n + (j + 1))) : ℝ) / (B : ℝ) ^ (j + 1)) := by
    intro n _
    simpa only [Nat.add_assoc] using Window.profileTailSeriesSummable hf hC.le hψc hB n
  have hm : ∀ j : ℕ, r < j → j ≤ Window.length B Y →
      S.mean (fun n => if E n then |(ψc (f (n + j)) : ℝ)| else 0) ≤ M := by
    intro j hj hjK
    let o : Offset (Window.offsets B Y) := ⟨j, mem_Icc.mpr ⟨by omega, hjK⟩⟩
    simpa only [S, E, ψc, centeredCoefficients, Int.cast_sub, o, Y] using hmoment o
  have hb := tailMeanSplit S E (fun n j => (ψc (f (n + j)) : ℝ)) hB hrK hM hs hm
  have heq (n K : ℕ) : Window.profileTail B f ψc n K =
      ∑' j : ℕ, (ψc (f (n + (K + 1 + j))) : ℝ) / (B : ℝ) ^ (K + 1 + j) :=
    Window.profileTailEqualsSeries hf hC.le hψc hB n K
  simp only [← heq] at hb
  change S.mean (fun n => |Window.profileTail B f ψc n (Window.length B Y)|) < ε at hfar
  change S.mean (fun n => if E n then |Window.profileTail B f ψc n r| else 0) ≤ _
  linarith

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.centeredTailUniform
