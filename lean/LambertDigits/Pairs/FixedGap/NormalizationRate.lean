import LambertDigits.Pairs.FixedGap.CentralNormalization

/-! # A quantitative normalization for the genuine Poisson mean -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), the elementary square-root
ratio estimate used in the explicit prime-count error term. -/
theorem squareRootMeanRatioBound {ell μ ν : ℝ} (hell : 0 < ell) (hμ : 0 < μ)
    (hν : 0 ≤ ν) (hle : μ ≤ ell) (hhalf : ell/2 ≤ μ) (hgap : ell-μ ≤ 20*ν) :
    1 ≤ sqrt (ell/μ) ∧ sqrt (ell/μ) ≤ 2 ∧
      |sqrt (ell/μ)-1| ≤ 40*ν/ell := by
  have hdiv1 : 1 ≤ ell/μ := (le_div_iff₀ hμ).mpr (by simpa using hle)
  have hdiv2 : ell/μ ≤ 2 := (div_le_iff₀ hμ).mpr (by linarith)
  have hs : sqrt (ell/μ)^2 = ell/μ := sq_sqrt (div_nonneg hell.le hμ.le)
  have hr1 : 1 ≤ sqrt (ell/μ) := le_sqrt_of_sq_le (by simpa using hdiv1)
  have hr2 : sqrt (ell/μ) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  refine ⟨hr1, hr2, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  calc
    _ ≤ ell/μ-1 := by nlinarith
    _ = (ell-μ)/μ := by field_simp
    _ ≤ 20*ν/μ := div_le_div_of_nonneg_right hgap hμ.le
    _ ≤ 40*ν/ell := (div_le_div_iff₀ hμ hell).mpr (by nlinarith)

/-- Paper: cor:single-gap (Corollary 4.7), the central mass has
quantitative relative normalization O(log ell/ell), with the true mean μ. -/
theorem centralMassNormalizationRate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ u : ℝ in atTop,
      |2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u-1| ≤
        K*(log (LambertDigits.Correlation.Interface.lam u)/LambertDigits.Correlation.Interface.lam u) := by
  obtain ⟨C, hC, hlocal⟩ := skellamLocalLaw
  refine ⟨4*C+40, by positivity, ?_⟩
  filter_upwards [modelMeanDeviationEventually,
    lambdaTendstoAtTop.eventually_gt_atTop 0,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1]
      with u hmean hlam hnu
  change 1 ≤ log (LambertDigits.Correlation.Interface.lam u) at hnu
  have hmu : 0 < modelMean u := lt_of_lt_of_le (by positivity : 0 < LambertDigits.Correlation.Interface.lam u/2) hmean.2.2
  have hr := squareRootMeanRatioBound hlam hmu (by linarith) (by linarith [hmean.1])
    hmean.2.2 hmean.2.1
  have hA := (hlocal (modelMean u) hmu).1
  have hscaled : sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u) *
      (2*sqrt (Real.pi*modelMean u)*centralMass u) =
        2*sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u)*centralMass u := by
    have he : sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)*sqrt (Real.pi*modelMean u) =
        sqrt (Real.pi*LambertDigits.Correlation.Interface.lam u) := by
      rw [← sqrt_mul (div_nonneg hlam.le hmu.le)]
      congr 1
      field_simp
      <;> ring
    calc
      _ = 2*(sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)*sqrt (Real.pi*modelMean u))*centralMass u := by ring
      _ = _ := by rw [he]
  rw [← hscaled]
  have herr : |sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u) *
      (2*sqrt (Real.pi*modelMean u)*centralMass u)-1| ≤
      2*(C/modelMean u) + 40*log (LambertDigits.Correlation.Interface.lam u)/LambertDigits.Correlation.Interface.lam u := by
    calc
      _ = |sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)*
          (2*sqrt (Real.pi*modelMean u)*centralMass u-1) +
          (sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)-1)| := by congr 1; ring
      _ ≤ |sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)*
          (2*sqrt (Real.pi*modelMean u)*centralMass u-1)| +
          |sqrt (LambertDigits.Correlation.Interface.lam u/modelMean u)-1| := abs_add_le _ _
      _ ≤ 2*(C/modelMean u) + 40*log (LambertDigits.Correlation.Interface.lam u)/LambertDigits.Correlation.Interface.lam u := by
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact add_le_add (mul_le_mul hr.2.1 hA (abs_nonneg _) (by norm_num)) hr.2.2
  have hCdiv : C/modelMean u ≤ 2*C/LambertDigits.Correlation.Interface.lam u :=
    (div_le_div_iff₀ hmu hlam).mpr (by nlinarith [hmean.2.2])
  apply herr.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hCdiv (by norm_num)) le_rfl).trans
  have hnum : 4*C+40*log (LambertDigits.Correlation.Interface.lam u) ≤ (4*C+40)*log (LambertDigits.Correlation.Interface.lam u) := by
    nlinarith
  convert! div_le_div_of_nonneg_right hnum hlam.le using 1 <;> ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.centralMassNormalizationRate
