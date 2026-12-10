import LambertDigits.Partial.CAPWindowSourceLimits
import LambertDigits.Partial.ActiveFieldExcess

/-! Natural CAP windows from the actual
joint residue-labelled P2 excess. -/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Partial
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open PartiallyActiveWindowTransfer PartiallyActiveWindow PartiallyActiveMarkField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: thm:res-partial (Theorem 3.19(ii)), actual CAP windows on
every real scale from the joint active residue-labelled field.
-/
theorem capWindowLimitsOfPairExcess
    (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r C L : ℕ) (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L)
    (htC : 2 * t ≤ C)
    (hpair : Tendsto (fun Y => max 0
      (((modelFamily d.activeOmegaData r C Y (1 / 2)
          (residueClassesLabel r C L hL Y (1 / 2))).Ptwo -
        (modelFamily d.activeOmegaData r C Y (1 / 2)
          (residueClassesLabel r C L hL Y (1 / 2))).qTarget
            (ResidueClassField.target (t := t) r C L Y (1 / 2))) /
        LambertDigits.Additive.Model.TameParameters.J C Y (1 / 2))) atTop (𝓝 0)) :
    ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t → ∀ h : ℤ, ∀ H : ℕ, 0 < H →
      Tendsto (d.capFourierWindowMean sites k hk r L ψ h (r * H)) atTop
        (𝓝 (CAPWindow.windowExp t r c L ψ
          (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H))) := by
  intro ψ hψ h H hH
  apply d.capFourierWindowMean_tendsto_of_phaseTest sites k hk r L ψ h (r * H)
  have hsource : Tendsto (fun Y => sourceError d.activeOmegaData r C L Y (1 / 2)
      (2 * (r * H))
      (CAPWindow.theta c (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H)))
      atTop (𝓝 0) := by
    let F := fun Y => modelFamily d.activeOmegaData r C Y (1 / 2)
      (residueClassesLabel r C L hL Y (1 / 2))
    apply active_joint_windows_tendsto d hr hL htL C htC
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      le_rfl F
    · exact modelFamily_eventually d.activeOmegaData r C (1 / 2)
        (fun Y => residueClassesLabel r C L hL Y (1 / 2))
    · exact hpair
    · positivity
  simpa only [Filter.principal_univ, inf_top_eq] using
    d.cap_phase_limit_of_sourceError sites k hk r C L hr hL H hH h Set.univ
      (by simpa only [Filter.principal_univ, inf_top_eq] using hsource) ⟨ψ, hψ⟩

/-- Paper: thm:res-partial (Theorem 3.19(ii)), actual finite CAP
windows from the sole uniform high-frequency input. This common
consumer does not assume a density different from one half.
-/
theorem capWindowLimitsOfHighInput
    (hhigh : UniformHighFrequencyInput d.activeProxyHighSum)
    (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L : ℕ) (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L) :
    ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t → ∀ h : ℤ, ∀ H : ℕ, 0 < H →
      Tendsto (d.capFourierWindowMean sites k hk r L ψ h (r * H)) atTop
        (𝓝 (CAPWindow.windowExp t r c L ψ
          (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H))) := by
  apply capWindowLimitsOfPairExcess d sites k hk r (2 * t) L hr hL htL le_rfl
  apply activeModelPairExcessOfHighInput d hhigh r (2 * t) L hr hL htL hrL
  change (t : ℝ) ≤ ((2 * t : ℕ) : ℝ)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) t]

/-- Paper: thm:res-partial (Theorem 3.19(ii)), every actual finite CAP
window for nonhalf activity, with the original local coefficients.
-/
theorem capWindowLimitsOfPartialAS
    (hAS : LambertDigits.Correlation.Interface.TheoremASPartialUniform)
    (hhalf : d.factors.κ₀ ≠ (1 / 2 : ℝ))
    (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L : ℕ) (hr : 0 < r) (hL : 0 < L) (htL : t ∣ L) (hrL : r ∣ L) :
    ∀ ψ : ℕ, ψ < LambertDigits.Binary.phasePeriod r t → ∀ h : ℤ, ∀ H : ℕ, 0 < H →
      Tendsto (d.capFourierWindowMean sites k hk r L ψ h (r * H)) atTop
        (𝓝 (CAPWindow.windowExp t r c L ψ
          (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h (r * H))) := by
  exact capWindowLimitsOfHighInput d (partialUniformHighFrequencyInput d hAS hhalf)
    sites k hk r L hr hL htL hrL

end LambertDigits.Partial

#print axioms LambertDigits.Partial.capWindowLimitsOfPairExcess
#print axioms LambertDigits.Partial.capWindowLimitsOfHighInput
#print axioms LambertDigits.Partial.capWindowLimitsOfPartialAS
