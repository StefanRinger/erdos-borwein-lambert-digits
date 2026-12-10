import LambertDigits.Profiles.Adaptive.WindowEnvelope
import LambertDigits.Profiles.Adaptive.WindowEnvelopeGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The literal exponential envelope after traversing square-root windows -/

noncomputable section
open Filter Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The exact exponential base printed in the comparison argument.
-/
def windowGrowthBase (c Γ : ℝ) : ℝ := (2 * Γ ^ 2) ^ (3 / c)

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
-/
theorem ProfileClass.windowGrowthBaseGtOne
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) : 1 < windowGrowthBase c Γ := by
  apply Real.one_lt_rpow
  · nlinarith [hK.gammaGeOne]
  · exact div_pos (by norm_num) hK.widthPos

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:bounded (Proposition F.33).
The full two-sided exponential envelope, with the exact signed floor and
the exact base M₀=(2Γ²)^(3/c), holds for every fixed c>0.
-/
theorem ProfileClass.centeredExponentialEnvelope
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (C : ℝ) (hC : 0 ≤ C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ V : ℕ in atTop, ∀ x : ℝ,
      s V * Real.sqrt (V : ℝ) ≤ C → |x| ≤ Real.sqrt (V : ℝ) / 4 →
      variation ψ V (centeredProfileIndex V x) ≤ C₁ * windowGrowthBase c Γ ^ |x| := by
  obtain ⟨A, hA, hgeom⟩ := hK.centeredVariationBoundEventually C hC
  let Q : ℝ := 2 * Γ ^ 2
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith [hK.gammaGeOne]
  have hQ0 : 0 < Q := by linarith
  refine ⟨A * Q ^ 2, by positivity, ?_⟩
  filter_upwards [hgeom, eventually_ge_atTop (40 : ℕ)] with V hbound hV
  intro x hspread hx
  let r : ℕ := ⌈3 * |x| / c⌉₊ + 1
  have hindex := centeredProfileIndexBounds hV hx
  have hcover := centeredProfileIndexStepCover hK.widthPos hV hx
  have hmain := hbound (centeredProfileIndex V x) r hindex.1 hspread hcover.1 hcover.2
  have hr : (r : ℝ) ≤ 3 * |x| / c + 2 := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 3 * |x| / c from div_nonneg (by positivity) hK.widthPos.le)
    dsimp [r]
    push_cast
    linarith
  have hpow : Q ^ r ≤ Q ^ 2 * windowGrowthBase c Γ ^ |x| := by
    calc
      Q ^ r = Q ^ (r : ℝ) := (Real.rpow_natCast Q r).symm
      _ ≤ Q ^ (3 * |x| / c + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hr
      _ = Q ^ 2 * windowGrowthBase c Γ ^ |x| := by
        have he : 3 * |x| / c + 2 = 2 + (3 / c) * |x| := by ring
        rw [he, Real.rpow_add hQ0, Real.rpow_two, Real.rpow_mul hQ0.le]
        rfl
  calc
    variation ψ V (centeredProfileIndex V x) ≤ A * Q ^ r := hmain
    _ ≤ A * (Q ^ 2 * windowGrowthBase c Γ ^ |x|) :=
      mul_le_mul_of_nonneg_left hpow hA.le
    _ = (A * Q ^ 2) * windowGrowthBase c Γ ^ |x| := by ring

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.windowGrowthBaseGtOne
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredExponentialEnvelope
