/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfRealWindow

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: eq:half-mismatch (Equation E.8), the literal mismatch endpoint tends to infinity. -/
theorem halfMismatchUpper_tendsto : Tendsto halfMismatchUpper atTop atTop :=
  Real.tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp Real.tendsto_log_atTop)

/-- Paper: lem:half-distance (Lemma E.15), the complete mismatch block has at most lambda harmonic mass. -/
theorem eventually_halfMismatch_mass_le :
    ∀ᶠ X : ℝ in atTop, LambertDigits.Arithmetic.Model.primeReciprocal (halfMismatchUpper X) ≤ lam X := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.exists_tendsto_primeReciprocal_sub_log_log
  have hM := (hB.comp halfMismatchUpper_tendsto).eventually_le_const
    (show B < B + 1 by linarith)
  filter_upwards [hM, eventually_gt_atTop (1 : ℝ),
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (5 * (B+1) / 3)] with X hm hX hl
  change LambertDigits.Arithmetic.Model.primeReciprocal (halfMismatchUpper X) -
    Real.log (Real.log (halfMismatchUpper X)) ≤ B + 1 at hm
  rw [halfMismatchUpper, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX] at hm
  change 5 * (B+1) / 3 ≤ lam X at hl
  change LambertDigits.Arithmetic.Model.primeReciprocal (Real.exp (Real.log X ^ (2/5 : ℝ))) ≤ lam X
  change LambertDigits.Arithmetic.Model.primeReciprocal (Real.exp (Real.log X ^ (2/5 : ℝ))) -
    (2/5 : ℝ) * lam X ≤ B+1 at hm
  linarith

/-- Paper: lem:half-distance (Lemma E.15), small real twists are uniformly negligible on the mismatch block. -/
theorem halfMismatch_phase_bound {X t : ℝ} {p : ℕ}
    (hX : 1 < X) (hp : p.Prime)
    (ht : |t| ≤ Real.log X ^ (-1 / 2 : ℝ))
    (hpU : (p : ℝ) ≤ halfMismatchUpper X) :
    |t * Real.log (p : ℝ)| ≤ Real.log X ^ (-1 / 10 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hup : Real.log (p : ℝ) ≤ Real.log X ^ (2 / 5 : ℝ) := by
    have hh := Real.log_le_log (by exact_mod_cast hp.pos) hpU
    simpa only [halfMismatchUpper, Real.log_exp] using hh
  rw [abs_mul, abs_of_nonneg hlogp]
  calc
    _ ≤ Real.log X ^ (-1/2 : ℝ) * Real.log X ^ (2/5 : ℝ) :=
      mul_le_mul ht hup hlogp (Real.rpow_nonneg (Real.log_pos hX).le _)
    _ = _ := by rw [← Real.rpow_add (Real.log_pos hX)]; norm_num

/-- Paper: lem:half-distance (Lemma E.15), the summed small-height replacement error is eventually at most one. -/
theorem eventually_halfMismatch_phase_error :
    ∀ᶠ X : ℝ in atTop,
      Real.log X ^ (-1/10 : ℝ) * LambertDigits.Arithmetic.Model.primeReciprocal (halfMismatchUpper X) ≤ 1 := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (1 : ℝ) (1/10 : ℝ) (by norm_num)).comp LambertDigits.PrimeInputs.lambda_tendsto
  simp only [Real.rpow_one] at hlim
  filter_upwards [eventually_halfMismatch_mass_le,
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop (1 : ℝ)] with X hm he hX
  have hh := mul_le_mul_of_nonneg_left hm
    (Real.rpow_nonneg (Real.log_pos hX).le (-1/10))
  have heq : Real.log X ^ (-1/10 : ℝ) = Real.exp (-(1/10 : ℝ) * lam X) := by
    rw [LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX]
    simp only [LambertDigits.Correlation.Natural.lam_eq_lambda, neg_div]
  rw [heq] at hh ⊢
  change LambertDigits.Collision.lambda X * Real.exp (-(1/10 : ℝ) * LambertDigits.Collision.lambda X) ≤ 1 at he
  simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, mul_comm] using hh.trans (by simpa only [LambertDigits.Correlation.Natural.lam_eq_lambda, mul_comm] using he)

/-- Paper: lem:half-distance (Lemma E.15), the actual real-character obstruction at small doubled height. -/
theorem halfNearRealDistance :
    ∀ᶠ X : ℝ in atTop, ∀ (A : ℝ) (P₀ : Set ℕ) (g : ℕ → ℂ) (θ : ℝ),
      PositiveBoundedMultiplicative g → PartialPrimeValues P₀ A X g θ →
      PhaseDistanceAtMost (lam X ^ (-(1/4 : ℝ))) (θ - 1/2) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ (1/125 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → ∀ t : ℝ,
          |2*t| < Real.log X ^ (-1/2 : ℝ) →
          halfMismatch P₀ A X - 1 ≤ distQ g χ t (X ^ (2 : ℕ)) := by
  have hsmall := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    LambertDigits.PrimeInputs.lambda_tendsto
  filter_upwards [eventually_halfMismatch_phase_error,
    hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1/4),
    eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with X herr hδ hX hlog
  intro A P₀ g θ hg hprime hnear q hq hqQ χ hχ t ht
  have hupper : halfMismatchUpper X ≤ X ^ (2 : ℕ) := by
    exact (LambertDigits.PrimeInputs.exp_log_rpow_le_self (zero_lt_one.trans hX) hlog (by norm_num)).trans (by nlinarith)
  have ht' : |t| ≤ Real.log X ^ (-1/2 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    linarith [abs_nonneg t]
  have hwindow := halfReal_window_lower hg hprime hnear hδ χ hχ hupper
    (Real.rpow_nonneg (Real.log_pos hX).le (-1/10))
    (fun p hp hpU => halfMismatch_phase_bound hX hp ht' hpU)
  have hm := halfMismatch_le_sum P₀ A X hq hqQ χ hχ
  linarith

#print axioms halfNearRealDistance
end LambertDigits.Correlation.Construction
