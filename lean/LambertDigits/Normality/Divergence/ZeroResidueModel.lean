import LambertDigits.Normality.Divergence.ZeroHeightMean
import LambertDigits.Normality.Divergence.ZeroSupportNatural

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem supportResidueProportion_residueUnit_eq {a : ℕ} (d : MStarDataDiv a)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) :
    supportResidueProportion (supportModulus w) (fun b => d.residueUnit w b ≠ 0) =
      truncatedSupportDensity d w := by
  have heq : (range (supportModulus w)).filter (fun b => d.residueUnit w b ≠ 0) =
      (range (supportModulus w)).filter (truncatedSupport d w) := by
    apply filter_congr
    intro b hb
    exact d.residueUnit_ne_zero_iff_truncatedSupport hS b
  unfold supportResidueProportion truncatedSupportDensity predicateResidueDensity
  convert congrArg (fun F : Finset ℕ => (F.card : ℝ) / (supportModulus w : ℝ)) heq using 1 <;> congr

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueUnit_periodic {a : ℕ} (d : MStarDataDiv a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (b : ℕ) :
    d.residueUnit w (b + supportModulus w) = d.residueUnit w b :=
  d.residueUnit_eq_of_modEq hS (by simp [Nat.ModEq])

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueGamma_periodic {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) :
    d.residueGamma w (b + supportModulus w) = d.residueGamma w b :=
  d.residueGamma_eq_of_modEq (by simp [Nat.ModEq])

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueHeight_periodic {a : ℕ} (d : MStarDataDiv a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) (c b : ℕ) :
    d.residueHeight c w (b + supportModulus w) = d.residueHeight c w b :=
  d.residueHeight_eq_of_modEq hS (by simp [Nat.ModEq]) c

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_residueHitKernel_le {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteHitKernel K ρ t r (t * L') Δ
          (fun b => d.residueUnit w b ≠ 0)
          (fun b => r * d.residueGamma w b) (d.residueHeight c w) j (b + j)) ≤
      truncatedSupportDensity d w * ((L' : ℝ) + ((r : ℝ) / t) * Δ) +
        d.residueHeightMeanBound c / t + 1 := by
  have h := mean_supportedFiniteHitKernel_le_of_height_mean
    K J ρ (supportModulus w) t r (t * L') Δ
    (fun b => d.residueUnit w b ≠ 0)
    (fun b => r * d.residueGamma w b) (d.residueHeight c w)
    (d.residueHeightMeanBound c) hρ hmass (supportModulus_pos w) ht
    (fun b => by rw [d.residueUnit_periodic hS b])
    (fun b => by rw [d.residueGamma_periodic w b])
    (d.residueHeight_periodic hS c) (d.mean_residueHeight_le hc hS)
  rw [d.supportResidueProportion_residueUnit_eq hS] at h
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  convert h using 1 <;> push_cast <;> field_simp <;> ring

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_residueTailKernel_le_one {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteTailKernel K ρ (c : ℝ) t r (t * L') Δ
          (fun b => d.residueUnit w b ≠ 0)
          (fun b => r * d.residueGamma w b) (d.residueHeight c w) j (b + j)) ≤ 1 := by
  exact mean_supportedFiniteTailKernel_le_one
    K J ρ (supportModulus w) t r (t * L') Δ (c : ℝ)
    (fun b => d.residueUnit w b ≠ 0)
    (fun b => r * d.residueGamma w b) (d.residueHeight c w)
    hρ hmass (supportModulus_pos w) (by exact_mod_cast hc) ht
    (fun b => by rw [d.residueUnit_periodic hS b])
    (fun b => by rw [d.residueGamma_periodic w b])
    (d.residueHeight_periodic hS c)

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_residueHitKernel_le_supportDensity {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) {w : ℕ} (hw : 0 < w) (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteHitKernel K ρ t r (t * L') Δ
          (fun b => d.residueUnit w b ≠ 0)
          (fun b => r * d.residueGamma w b) (d.residueHeight c w) j (b + j)) ≤
      (supportDensity d.coeff + 2 / (w : ℝ)) * ((L' : ℝ) + ((r : ℝ) / t) * Δ) +
        d.residueHeightMeanBound c / t + 1 := by
  have he := supportDensity_truncated_error d hw hS
  have hD : truncatedSupportDensity d w ≤ supportDensity d.coeff + 2 / (w : ℝ) := by
    have h := (abs_le.mp he).1
    linarith
  apply (d.mean_residueHitKernel_le hc hS K J ρ t r L' Δ hρ hmass ht).trans
  have hmain := mul_le_mul_of_nonneg_right hD
    (show (0 : ℝ) ≤ (L' : ℝ) + ((r : ℝ) / t) * Δ by positivity)
  linarith

#check @supportResidueProportion_residueUnit_eq
#print axioms supportResidueProportion_residueUnit_eq
#check @residueUnit_periodic
#print axioms residueUnit_periodic
#check @residueGamma_periodic
#print axioms residueGamma_periodic
#check @residueHeight_periodic
#print axioms residueHeight_periodic
#check @mean_residueHitKernel_le
#print axioms mean_residueHitKernel_le
#check @mean_residueTailKernel_le_one
#print axioms mean_residueTailKernel_le_one
#check @mean_residueHitKernel_le_supportDensity
#print axioms mean_residueHitKernel_le_supportDensity

end MStarDataDiv
end LambertDigits.Normality.Divergence
