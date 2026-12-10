import LambertDigits.Transcendence.LinearForms.AnalyticNormSum

/-!
# Quantitative comparison of the two actual CW jet families

The exponential is the only perturbed factor; all algebraic factors
and the dyadic normalization remain identical.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

open LambertDigits.Resonance.Geometry.Converse

theorem cwComplexSummand_eq_perturbed (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P)
    (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)) (z : ℂ) :
    cwComplexSummand b P p q J r k c t i j z =
      cwAnalyticSummand b P p q J r k c t i j z *
        Complex.exp (-((j : ℕ) : ℂ) *
          (((p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ) : ℝ) : ℂ) * z) := by
  have he : Complex.exp ((((i : ℕ) : ℂ) * (Real.log (b.u : ℝ) : ℂ) +
      ((j : ℕ) : ℂ) * (Real.log (b.v : ℝ) : ℂ)) * z) =
      Complex.exp ((Real.log (b.u : ℝ) : ℂ) *
        (((i : ℕ) : ℂ) + ((j : ℕ) : ℂ) * ((p : ℂ) / (q : ℂ))) * z) *
      Complex.exp (-((j : ℕ) : ℂ) *
        (((p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ) : ℝ) : ℂ) * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold cwComplexSummand cwAnalyticSummand
  rw [he]
  ring

theorem cw_perturbation_phase_norm_le (b : BakerPair) (p : ℤ)
    (q L S J j : ℕ) (z : ℂ) (ε : ℝ) (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (hΛ : |cwLinearForm b p q| ≤ ε) (hj : j * 2 ^ J ≤ L)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (S : ℝ)) :
    ‖-(j : ℂ) *
      (((p : ℝ) / (q : ℝ) * Real.log (b.u : ℝ) - Real.log (b.v : ℝ) : ℝ) : ℂ) * z‖ ≤
      6 * (L : ℝ) * (S : ℝ) * ε := by
  have hδ := cw_theta_log_error_abs_le b p q hq ε hΛ
  have hjz := cw_support_radius_bound L S J j z hj hz
  simp only [norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (j : ℝ) * ε * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg j)) (norm_nonneg z)
    _ = ((j : ℝ) * ‖z‖) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hjz hε

/-- Raw comparison on the same outer ball as the growth estimate. -/
theorem cwComplexJet_sub_analytic_norm_le_raw (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k : ℕ) (c : CWCoefficients P) (B K ε : ℝ)
    (hq : 1 ≤ q) (hB : 1 ≤ B) (hp : |(p : ℝ)| ≤ B) (hL : 1 ≤ P.L)
    (hr : r ≤ P.T) (hk : k ≤ P.T) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hcoeff : cwCoefficientBound P c K) (hsupport : cwSupport P J c)
    (hΛ1 : |cwLinearForm b p q| ≤ 1) (hΛ : |cwLinearForm b p q| ≤ ε)
    (hsmall : 6 * (P.L : ℝ) * (P.S : ℝ) * ε ≤ 1) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ)) :
    ‖cwComplexJet b P p q J r k c z - cwAnalyticJet b P p q J r k c z‖ ≤
      cwAnalyticRawBound b P B K * (2 * (6 * (P.L : ℝ) * (P.S : ℝ) * ε)) := by
  let E : ℝ := 6 * (P.L : ℝ) * (P.S : ℝ) * ε
  let U := cwAnalyticSummandBound b P B K
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hU : 0 ≤ U := cwAnalyticSummandBound_nonneg b P B K (by linarith) hK
  have hterm (t : Fin P.R × Fin P.M) (i j : Fin (P.L + 1)) :
      ‖cwComplexSummand b P p q J r k c t i j z -
        cwAnalyticSummand b P p q J r k c t i j z‖ ≤ U * (2 * E) := by
    by_cases hc : c t i j = 0
    · simpa only [cwComplexSummand, cwAnalyticSummand, hc, Int.cast_zero, zero_mul,
        sub_self, norm_zero] using mul_nonneg hU (mul_nonneg (by norm_num) hE)
    have hj : (j : ℕ) * 2 ^ J ≤ P.L := by
      by_contra! hj
      exact hc (hsupport t i j (Or.inr hj))
    have hphase := cw_perturbation_phase_norm_le b p q P.L P.S J (j : ℕ) z ε hq hε hΛ hj hz
    have hnorm := cwAnalyticSummand_norm_le b P p q J r k c B K hq hB hp hL hr hk hK
      hcoeff hsupport hΛ1 z hz t i j
    rw [cwComplexSummand_eq_perturbed]
    apply (complex_mul_exp_sub_self_norm_le _ _ (hphase.trans hsmall)).trans
    exact mul_le_mul hnorm (mul_le_mul_of_nonneg_left hphase (by norm_num))
      (by positivity) hU
  have hsum := cw_threefold_norm_sum_le P
    (fun t i j => cwComplexSummand b P p q J r k c t i j z -
      cwAnalyticSummand b P p q J r k c t i j z) (U * (2 * E)) hterm
  have hid : cwComplexJet b P p q J r k c z - cwAnalyticJet b P p q J r k c z =
      ((2 : ℂ) ^ (J * r))⁻¹ * ∑ t, ∑ i, ∑ j,
        (cwComplexSummand b P p q J r k c t i j z -
          cwAnalyticSummand b P p q J r k c t i j z) := by
    change ((2 : ℂ) ^ (J * r))⁻¹ * (∑ t, ∑ i, ∑ j,
      cwComplexSummand b P p q J r k c t i j z) -
      ((2 : ℂ) ^ (J * r))⁻¹ * (∑ t, ∑ i, ∑ j,
        cwAnalyticSummand b P p q J r k c t i j z) = _
    simp only [Finset.sum_sub_distrib, mul_sub]
  rw [hid, norm_mul]
  calc
    _ ≤ 1 * (((P.R * P.M * (P.L + 1) ^ 2 : ℕ) : ℝ) * (U * (2 * E))) :=
      mul_le_mul (cw_jet_scaling_norm_le_one J r) hsum (norm_nonneg _) (by norm_num)
    _ = _ := by unfold cwAnalyticRawBound; dsimp [U, E]; ring

/-- Closed uniform jet comparison bound exp(-Y/2), on the entire outer ball. -/
theorem cwComplexJet_sub_analytic_norm_le_exp (b : BakerPair) (ν : ℕ) (B a : ℝ)
    (hν : 4 ≤ ν) (hB0 : cwSeedHeightThreshold b.degree ν 1 ≤ B)
    (hquad : 2 * ((a + 360 * (b.degree : ℝ) + 24 * cwAnalyticLogHeight b + 5) + 13) ≤
      (ν : ℝ) ^ 2)
    (p : ℤ) (q J r k : ℕ) (hq : 1 ≤ q) (hheight : logarithmicHeight p q ≤ B)
    (c : CWCoefficients (cwParameters b.degree ν B))
    (hr : r ≤ (cwParameters b.degree ν B).T) (hk : k ≤ (cwParameters b.degree ν B).T)
    (hcoeff : cwCoefficientBound (cwParameters b.degree ν B) c (Real.exp (a * cwScale ν 7 B)))
    (hsupport : cwSupport (cwParameters b.degree ν B) J c)
    (hΛ : |cwLinearForm b p q| ≤ Real.exp (-cwScale ν 9 B)) (z : ℂ)
    (hz : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * ((cwParameters b.degree ν B).S : ℝ)) :
    ‖cwComplexJet b (cwParameters b.degree ν B) p q J r k c z -
      cwAnalyticJet b (cwParameters b.degree ν B) p q J r k c z‖ ≤
      Real.exp (-cwScale ν 9 B / 2) := by
  let P := cwParameters b.degree ν B
  let X := cwScale ν 7 B
  let Y := cwScale ν 9 B
  let C := a + 360 * (b.degree : ℝ) + 24 * cwAnalyticLogHeight b + 5
  have hB := (cw_seed_threshold_bounds b.degree ν 1 B hB0).1
  have hν2 : 2 ≤ ν := by omega
  have hX : 0 ≤ X := cw_scale_seven_nonneg ν B hB
  have hY : 0 ≤ Y := (by norm_num : (0 : ℝ) ≤ 1).trans
    (cw_scale_one_le ν 9 B (by omega) hB)
  have hε1 : Real.exp (-Y) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -Y ≤ 0 by linarith)
  have hΛ1 : |cwLinearForm b p q| ≤ 1 := hΛ.trans hε1
  have hp : |(p : ℝ)| ≤ B := (max_le_iff.mp (max_le_iff.mp hheight).1).1
  have hL : 1 ≤ P.L := one_le_pow₀ (by omega)
  have hE : 6 * (P.L : ℝ) * (P.S : ℝ) * Real.exp (-Y) ≤
      12 * X * Real.exp (-Y) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left (cw_budget_LS b.degree ν B hν2 hB)
      (by norm_num : (0 : ℝ) ≤ 6)
    nlinarith
  have hsmall : 6 * (P.L : ℝ) * (P.S : ℝ) * Real.exp (-Y) ≤ 1 :=
    hE.trans (cw_analytic_small_perturbation ν B hν hB)
  have hraw := cwComplexJet_sub_analytic_norm_le_raw b P p q J r k c B
    (Real.exp (a * X)) (Real.exp (-Y)) hq (by linarith) hp hL hr hk
    (Real.exp_pos _).le (Real.exp_pos _).le hcoeff hsupport hΛ1 hΛ hsmall z hz
  have houter : cwAnalyticRawBound b P B (Real.exp (a * X)) ≤ Real.exp (C * X) :=
    cwAnalyticRawBound_le_exp b ν B a hν2 hB0
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  apply hraw.trans
  calc
    _ ≤ Real.exp (C * X) * (2 * (12 * X * Real.exp (-Y))) :=
      mul_le_mul houter (mul_le_mul_of_nonneg_left hE (by norm_num))
        (by positivity) (Real.exp_pos _).le
    _ = Real.exp (C * X) * (12 * X) * 2 * Real.exp (-Y) := by ring
    _ ≤ Real.exp (C * X) * (12 * X) * Real.exp 1 * Real.exp (-Y) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ Real.exp ((C + 13) * X - Y) :=
      cw_analytic_comparison_budget C ν B (by omega) hB
    _ ≤ Real.exp (-Y / 2) := cw_analytic_comparison_error_le C ν B hB hquad

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwComplexSummand_eq_perturbed
#print axioms LambertDigits.Transcendence.LinearForms.cw_perturbation_phase_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cwComplexJet_sub_analytic_norm_le_raw
#print axioms LambertDigits.Transcendence.LinearForms.cwComplexJet_sub_analytic_norm_le_exp
