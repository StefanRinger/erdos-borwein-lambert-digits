import LambertDigits.Profiles.Adaptive.CenteredTailUniform
import LambertDigits.Profiles.Adaptive.ProfilePhaseMeans

/-! # The complete arithmetic phase-tail error of Proposition
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages (Sample)
open LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 3 and Equation bounded:limit.
All moment and common-event inputs are discharged. The actual centered
Weyl mean and every fixed truncation differ by epsilon plus C B^(-r).
-/
theorem ProfileClass.centeredPhaseTail
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hspread : ∀ i, s (v i) * sqrt (v i : ℝ) ≤ C₀)
    (t : ℝ) (hY : ∀ i, 2 ≤ shiftedScale (v i) t) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      |‖(Window.sourceSample (shiftedScale (v i) t) (hY i)).complexMean
          (fun n => phaseChar (profileOrbit B f (centeredCoefficients ψ (v i)) n))‖ -
        ‖(Window.sourceSample (shiftedScale (v i) t) (hY i)).complexMean
          (fun n => phaseChar (profileTruncation B f (centeredCoefficients ψ (v i)) n r))‖| ≤
        ε + C / (B : ℝ) ^ r := by
  obtain ⟨ρ, hρ, M, hM, hmom⟩ :=
    hK.centeredProfileMomentEventually hB hf v hv C₀ hC₀ hspread t
  have hmoment : ∀ᶠ i : ℕ in atTop,
      ∀ j : Offset (Window.offsets B (shiftedScale (v i) t)),
        (Window.sourceSample (shiftedScale (v i) t) (hY i)).mean (fun n =>
          if Window.commonEvent B f ρ (shiftedScale (v i) t) n then
            |(ψ (f (n + j.val)) : ℝ) - (ψ (v i) : ℝ)| else 0) ≤ M := by
    filter_upwards [hmom] with i hi
    obtain ⟨_, hi⟩ := hi
    exact hi
  refine ⟨2 * Real.pi * M, by positivity, ?_⟩
  intro r ε hε
  have hYtop := shiftedScaleTendsto hv t
  have hbad : Tendsto (fun i =>
      2 * (1 - Window.commonMass B f ρ (shiftedScale (v i) t))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((Window.commonMassTendsto hB hf hρ).comp hYtop)).const_mul 2
  have heps : 0 < ε / (4 * Real.pi) := div_pos hε (by positivity)
  filter_upwards [centeredTailUniform hB hf hK hv t ρ M hM.le hY hmoment r heps,
    hbad.eventually_lt_const (show 0 < ε / 2 by linarith)] with i htail hbad'
  let Y := shiftedScale (v i) t
  let S := Window.sourceSample Y (hY i)
  let E := Window.commonEvent B f ρ Y
  let ψc := centeredCoefficients ψ (v i)
  have hp := phaseMeanComparison S E
    (fun n => profileOrbit B f ψc n) (fun n => profileTruncation B f ψc n r)
  have heq (n : ℕ) : profileOrbit B f ψc n - profileTruncation B f ψc n r =
      Window.profileTail B f ψc n r := by
    have h := profileOrbitSplit hf (hK.centered (v i)) hB n r
    change profileTruncation B f ψc n r + Window.profileTail B f ψc n r =
      profileOrbit B f ψc n at h
    linarith
  simp only [heq] at hp
  have hmass : sampleEvent S E = Window.commonMass B f ρ Y :=
    sampleEventUniform (Window.source Y) (Window.sourceNonempty (hY i)) E
  rw [hmass] at hp
  change S.mean (fun n => if E n then |Window.profileTail B f ψc n r| else 0) ≤
    ε / (4 * Real.pi) + M / (B : ℝ) ^ r at htail
  have ht := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 * Real.pi by positivity)
  have he : 2 * Real.pi * (ε / (4 * Real.pi) + M / (B : ℝ) ^ r) =
      ε / 2 + (2 * Real.pi * M) / (B : ℝ) ^ r := by
    have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
    field_simp [Real.pi_ne_zero, hB0] <;> ring
  rw [he] at ht
  change |‖S.complexMean (fun n => phaseChar (profileOrbit B f ψc n))‖ -
    ‖S.complexMean (fun n => phaseChar (profileTruncation B f ψc n r))‖| ≤ _
  change 2 * (1 - Window.commonMass B f ρ Y) < ε / 2 at hbad'
  linarith

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredPhaseTail
