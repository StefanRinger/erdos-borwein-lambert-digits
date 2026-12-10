import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedBoundaryScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.ASScales

noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations LambertDigits.Correlation.Construction
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:directed, dividing the actual block estimate
by LM gives the stated main term and twice the one-direction row budget.
-/
theorem directedBlockTestNormalization (L K V G R S M δ : ℝ)
    (hL : L≠0) (hM : M≠0) :
    (2*M*S*K*R+2*M*K*G*V*δ)/(L*M) =
      2*S*K*R/L+2*(K/L*G*V)*δ := by
  field_simp

/-- Paper: as:directed, all exceptional-block and overlap
errors are at most 3 exp(-L), uniformly in the moving h before its choice.
-/
theorem paperDirectedBoundaryUniform (W : ℝ) (hW : 1≤W) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (A : ℕ), 1000≤A → ∀ (h : ℕ), (h:ℝ)≤L^(1/100:ℝ) →
      ∀ (N : ℕ), Real.exp (L^A/2)≤(N:ℝ) →
      let M := (⌈Real.exp (103*L)⌉₊:ℝ)
      let D := Real.exp (4*primeSupplyCount W L)/L*
        (5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L
      2*D*Real.exp (-(2*⌊L⌋₊:ℕ))+
        ((h:ℝ)*Real.exp (100*L+1))/M*D+2*M/(N:ℝ)*D ≤
          3*Real.exp (-L) := by
  filter_upwards [eventually_retained_row_scale W hW,
    eventually_ge_atTop (212:ℝ)] with L hrow hlarge
  intro A hA h hshift N hN
  dsimp only
  have hL : 1≤L := by linarith
  have hMlo : Real.exp (103*L)≤(⌈Real.exp (103*L)⌉₊:ℝ) := Nat.le_ceil _
  have hMhi : (⌈Real.exp (103*L)⌉₊:ℝ)≤2*Real.exp (103*L) := by
    have hc := Nat.ceil_lt_add_one (Real.exp_pos (103*L)).le
    have he := Real.one_le_exp (show 0≤103*L by linarith)
    linarith
  have hNlarge : Real.exp (106*L)≤(N:ℝ) := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hN
    have hp : L^2≤L^A := pow_le_pow_right₀ hL (by omega)
    nlinarith
  exact retained_boundary_error_bound L
    (Real.exp (4*primeSupplyCount W L)/L*
      (5:ℝ)^(400*Real.log L)*(8*W)^primeSupplyCount W L)
    h 2 (⌈Real.exp (103*L)⌉₊:ℝ) N (by linarith) (by positivity)
    (Nat.cast_nonneg _) (by norm_num) hrow
    (as_shift_le_exp_quarter hL h hshift)
    (by have he := Real.add_one_le_exp (L/4); linarith)
    hMlo hMhi hNlarge

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.directedBlockTestNormalization
#print axioms LambertDigits.Foundations.Analytic.paperDirectedBoundaryUniform
