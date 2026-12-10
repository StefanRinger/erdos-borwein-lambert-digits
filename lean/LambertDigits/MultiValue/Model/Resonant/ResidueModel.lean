import LambertDigits.MultiValue.Model.Resonant.Data

/-! # Exact residue averages for the weighted resonant exponent

support and signed height are preserved literally;
the small-prime exponent is the actual periodic weighted sum.
-/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Resonant.Data
variable {c R : ℕ} (d : Data c R)

theorem residueUnit_periodic {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) (b : ℕ) :
    d.residueUnit w (b + supportModulus w) = d.residueUnit w b :=
  d.model.residueUnit_periodic hS b

theorem residueGamma_periodic (w b : ℕ) :
    d.residueGamma w (b + supportModulus w) = d.residueGamma w b :=
  d.residueGamma_eq_of_modEq (by simp [Nat.ModEq])

theorem residueHeight_periodic {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w) (b : ℕ) :
    d.residueHeight w (b + supportModulus w) = d.residueHeight w b :=
  d.model.residueHeight_periodic hS c b

/-- any genuine finite weighted law satisfies the
support-sensitive hit average with the maximum-weight buffer.
-/
theorem mean_residueHitKernel_le {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteHitKernel K ρ t 1 (t * L') (R * Δ)
          (fun b => d.residueUnit w b ≠ 0)
          (d.residueGamma w) (d.residueHeight w) j (b + j)) ≤
      LambertDigits.Normality.Divergence.truncatedSupportDensity d.model w * ((L' : ℝ) + ((R : ℝ) / t) * Δ) +
        d.residueHeightMeanBound / t + 1 := by
  have hh := mean_supportedFiniteHitKernel_le_of_height_mean
    K J ρ (supportModulus w) t 1 (t * L') (R * Δ)
    (fun b => d.residueUnit w b ≠ 0) (d.residueGamma w) (d.residueHeight w)
    d.residueHeightMeanBound hρ hmass (supportModulus_pos w) ht
    (fun b => by rw [d.residueUnit_periodic hS b])
    (d.residueGamma_periodic w) (d.residueHeight_periodic hS)
    (d.model.mean_residueHeight_le d.base_ge_two hS)
  have he : supportResidueProportion (supportModulus w) (fun b => d.residueUnit w b ≠ 0) =
      LambertDigits.Normality.Divergence.truncatedSupportDensity d.model w :=
    d.model.supportResidueProportion_residueUnit_eq hS
  rw [he] at hh
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  convert hh using 1 <;> push_cast <;> field_simp <;> ring

/-- the exact tail-kernel residue average is at most
one for the same weighted exponent and the same maximum-weight buffer.
-/
theorem mean_residueTailKernel_le_one {w : ℕ} (hS : ∀ p ∈ d.S₀, p ≤ w)
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t L' Δ : ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), ∑ j ∈ J,
        supportedFiniteTailKernel K ρ (c : ℝ) t 1 (t * L') (R * Δ)
          (fun b => d.residueUnit w b ≠ 0)
          (d.residueGamma w) (d.residueHeight w) j (b + j)) ≤ 1 := by
  exact mean_supportedFiniteTailKernel_le_one
    K J ρ (supportModulus w) t 1 (t * L') (R * Δ) (c : ℝ)
    (fun b => d.residueUnit w b ≠ 0) (d.residueGamma w) (d.residueHeight w)
    hρ hmass (supportModulus_pos w) (by exact_mod_cast d.base_ge_two) ht
    (fun b => by rw [d.residueUnit_periodic hS b])
    (d.residueGamma_periodic w) (d.residueHeight_periodic hS)

end LambertDigits.MultiValue.Model.Resonant.Data
