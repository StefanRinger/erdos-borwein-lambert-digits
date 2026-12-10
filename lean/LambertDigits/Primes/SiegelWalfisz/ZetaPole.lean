module

public import LambertDigits.Primes.SiegelWalfisz.LDefinitions
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The bounded remainder after removing the zeta pole

This module treats the zeta-pole component of the prime-block argument.
The regularized zeta function agrees with the product of the Riemann
zeta function and its linear pole factor away from the pole.
The definition at the pole uses the removable extension.
At 1 the function is explicitly set to residue value 1.
The raw expression `(s-1) * riemannZeta s` would be zero there.
-/

public section

noncomputable section
open Filter Set
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

theorem regularizedZeta_eq_update :
    regularizedZeta =
      Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 := by
  funext s
  by_cases hs : s = 1
  · simp [regularizedZeta, hs]
  · simp [regularizedZeta, hs, Function.update_of_ne hs]

/-- Exactly the existing pole removal for the principal character modulo one. -/
theorem regularizedZeta_eq_LFunctionTrivChar₁ :
    regularizedZeta = DirichletCharacter.LFunctionTrivChar₁ 1 := by
  rw [regularizedZeta_eq_update]
  simp [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq]

/-- The existing theorem that the pole-removed function is entire, not a new singularity theorem. -/
theorem differentiable_regularizedZeta : Differentiable ℂ regularizedZeta := by
  rw [regularizedZeta_eq_LFunctionTrivChar₁]
  exact DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem differentiableAt_regularizedZeta_of_ne {s : ℂ} (_hs : s ≠ 1) :
    DifferentiableAt ℂ regularizedZeta s := differentiable_regularizedZeta s

theorem continuousAt_regularizedZeta_one : ContinuousAt regularizedZeta 1 :=
  differentiable_regularizedZeta.continuous.continuousAt

theorem regularizedZeta_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    regularizedZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · simp [regularizedZeta, hs1]
  · simpa only [regularizedZeta, if_neg hs1] using
      mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)

theorem deriv_regularizedZeta_of_ne {s : ℂ} (hs : s ≠ 1) :
    deriv regularizedZeta s =
      riemannZeta s + (s - 1) * deriv riemannZeta s := by
  rw [regularizedZeta_eq_LFunctionTrivChar₁]
  simpa only [DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq, add_comm] using
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs

theorem regularizedZeta_logDeriv_eq {s : ℂ} (hs : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    deriv regularizedZeta s / regularizedZeta s =
      deriv riemannZeta s / riemannZeta s + 1 / (s - 1) := by
  rw [deriv_regularizedZeta_of_ne hs, regularizedZeta, if_neg hs]
  field_simp [hz, sub_ne_zero.mpr hs]
  <;> ring

/-- An actual compact remainder independent of the prime block and its X. -/
theorem zeta_pole_remainder_bound :
  ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ 1 →
    ‖lQuotient (1 : DirichletCharacter ℂ 1) σ τ +
      1 / (complexPoint σ τ - 1)‖ ≤ C := by
  let K : Set (ℝ × ℝ) := Set.Icc 1 2 ×ˢ Set.Icc (-1) 1
  let point : ℝ × ℝ → ℂ := fun p => complexPoint p.1 p.2
  let F : ℝ × ℝ → ℂ := fun p =>
    deriv regularizedZeta (point p) / regularizedZeta (point p)
  have hp : Continuous point := by
    dsimp [point, complexPoint]
    fun_prop
  have hne : ∀ p ∈ K, regularizedZeta (point p) ≠ 0 := by
    intro p hpK
    apply regularizedZeta_ne_zero
    simpa only [point, complexPoint, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_self, add_zero] using hpK.1.1
  have hF : ContinuousOn F K :=
    (differentiable_regularizedZeta.deriv.continuous.comp hp).continuousOn.div
      (differentiable_regularizedZeta.continuous.comp hp).continuousOn hne
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro σ τ hσ hσ2 hτ
  have hsre : (complexPoint σ τ).re = σ := by simp [complexPoint]
  have hs : complexPoint σ τ ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    rw [hsre, Complex.one_re] at hre
    linarith
  have hz : riemannZeta (complexPoint σ τ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; exact hσ.le)
  have hpK : (σ, τ) ∈ K := ⟨⟨hσ.le, hσ2⟩, abs_le.mp hτ⟩
  calc
    _ = ‖F (σ, τ)‖ := by
      dsimp [lQuotient, F, point]
      rw [DirichletCharacter.LFunction_modOne_eq,
        regularizedZeta_logDeriv_eq hs hz]
    _ ≤ C := hC _ hpK
    _ ≤ max C 1 := le_max_left _ _

#print axioms differentiable_regularizedZeta
#print axioms zeta_pole_remainder_bound

end LambertDigits.Primes.SiegelWalfisz
