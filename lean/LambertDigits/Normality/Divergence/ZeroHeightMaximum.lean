import LambertDigits.Normality.Divergence.ZeroHeightMoment

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueHeight_maximal_mass_tendsto_zero {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w : ℕ → ℕ) (J : ℕ → Finset ℕ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hS : ∀ᶠ N : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w N)
    (A : ℝ) (k : ℕ)
    (hsize : ∀ᶠ N : ℕ in atTop, ((J N).card : ℝ) ≤ A * (lam N) ^ k) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (w N) : ℝ)) *
        (((range (supportModulus (w N))).filter (fun b => ∃ j ∈ J N,
          (lam N) ^ (1 / 4 : ℝ) < (d.residueHeight c (w N) (b + j) : ℝ))).card : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨θ, C, hθ, hC, hbound⟩ := d.exists_residueHeight_maximal_bound hc
  have hlim := ((polynomial_exp_quarter_decay k hθ).comp hlam).const_mul (A * C)
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [hS, hsize] with N hSN hsizeN
  calc
    _ ≤ ((J N).card : ℝ) * C * Real.exp (-θ * (lam N) ^ (1 / 4 : ℝ)) :=
      hbound (w N) hSN (J N) ((lam N) ^ (1 / 4 : ℝ))
    _ ≤ (A * (lam N) ^ k) * C * Real.exp (-θ * (lam N) ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsizeN hC.le) (Real.exp_pos _).le
    _ = _ := by simp only [Function.comp_apply]; ring

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueHeight_linear_maximal_mass_tendsto_zero {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w S : ℕ → ℕ) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop)
    (hS₀ : ∀ᶠ N : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w N)
    (A : ℝ) (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * lam N) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (w N) : ℝ)) *
        (((range (supportModulus (w N))).filter (fun b => ∃ j ∈ Ioc 0 (S N),
          (lam N) ^ (1 / 4 : ℝ) < (d.residueHeight c (w N) (b + j) : ℝ))).card : ℝ))
      atTop (𝓝 0) := by
  have h := d.residueHeight_maximal_mass_tendsto_zero hc w (fun N => Ioc 0 (S N))
    lam hlam hS₀ A 1 (by simpa only [Nat.card_Ioc, Nat.sub_zero, pow_one] using hS)
  convert h using 1
  funext N
  congr

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem loglog_nat_tendsto_atTop :
    Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueHeight_loglog_maximal_mass_tendsto_zero {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w S : ℕ → ℕ)
    (hS₀ : ∀ᶠ N : ℕ in atTop, ∀ p ∈ d.S₀, p ≤ w N)
    (A : ℝ)
    (hS : ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ A * Real.log (Real.log (N : ℝ))) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (w N) : ℝ)) *
        (((range (supportModulus (w N))).filter (fun b => ∃ j ∈ Ioc 0 (S N),
          (Real.log (Real.log (N : ℝ))) ^ (1 / 4 : ℝ) <
            (d.residueHeight c (w N) (b + j) : ℝ))).card : ℝ)) atTop (𝓝 0) := by
  exact d.residueHeight_linear_maximal_mass_tendsto_zero hc w S _
    loglog_nat_tendsto_atTop hS₀ A hS

#check @residueHeight_maximal_mass_tendsto_zero
#print axioms residueHeight_maximal_mass_tendsto_zero
#check @residueHeight_linear_maximal_mass_tendsto_zero
#print axioms residueHeight_linear_maximal_mass_tendsto_zero
#check @loglog_nat_tendsto_atTop
#print axioms loglog_nat_tendsto_atTop
#check @residueHeight_loglog_maximal_mass_tendsto_zero
#print axioms residueHeight_loglog_maximal_mass_tendsto_zero

end MStarDataDiv
end LambertDigits.Normality.Divergence
