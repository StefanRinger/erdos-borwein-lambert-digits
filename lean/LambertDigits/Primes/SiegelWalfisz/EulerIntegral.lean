import LambertDigits.Primes.SiegelWalfisz.Assumptions
import LambertDigits.Primes.SiegelWalfisz.Parameter
import LambertDigits.PrimeInputs.LargeHeightMellinEuler
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The horizontal integral of the logarithmic Euler product

The existing identity exp(eulerLog)=L is differentiated, and then
two absolutely convergent series are subtracted. No new interchange
of sum and integral is needed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace LambertDigits.Primes.SiegelWalfisz

theorem summable_logEuler_rpow {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => LambertDigits.PrimeInputs.logEulerCoeff χ t n *
      (((n : ℝ) ^ (-δ) : ℝ) : ℂ)) := by
  have hmajor : Summable (fun n : ℕ => (n : ℝ) ^ (-δ - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply hmajor.of_norm_bounded
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [LambertDigits.PrimeInputs.log_euler_coeff_zero, zero_mul, norm_zero]
    exact Real.rpow_nonneg (by norm_num) _
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  calc
    _ ≤ (1 / (n : ℝ)) * (n : ℝ) ^ (-δ) :=
      mul_le_mul_of_nonneg_right (LambertDigits.PrimeInputs.norm_log_euler_coeff_le χ t n)
        (Real.rpow_nonneg hn0.le _)
    _ = (n : ℝ) ^ (-δ - 1) := by
      rw [Real.rpow_sub hn0, Real.rpow_one]
      ring

/-- An endpoint Euler log is an absolutely convergent damped Euler series. -/
theorem eulerLog_horizontal_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t δ : ℝ) :
    LambertDigits.PrimeInputs.eulerLog χ (complexPoint (1 + δ) (-t)) =
      ∑' n : ℕ, LambertDigits.PrimeInputs.logEulerCoeff χ t n * (((n : ℝ) ^ (-δ) : ℝ) : ℂ) := by
  have hpoint : complexPoint (1 + δ) (-t) =
      1 + (δ : ℂ) - (t : ℂ) * Complex.I := by
    simp only [complexPoint, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg]
    ring
  rw [hpoint, ← LambertDigits.PrimeInputs.l_series_log_euler_coeff_eq_euler_log, LSeries]
  apply tsum_congr
  intro n
  rw [LSeries.term_def₀ (LambertDigits.PrimeInputs.log_euler_coeff_zero χ t),
    Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp only [Complex.ofReal_neg, Complex.ofReal_natCast]

theorem deriv_eulerLog_eq_lQuotient {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    deriv (LambertDigits.PrimeInputs.eulerLog χ) s = deriv χ.LFunction s / χ.LFunction s := by
  have hU : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have he : DifferentiableAt ℂ (LambertDigits.PrimeInputs.eulerLog χ) s :=
    (LambertDigits.PrimeInputs.eulerLog_differentiableOn χ).differentiableAt (hU.mem_nhds hs)
  have heq : χ.LFunction =ᶠ[𝓝 s]
      (fun z : ℂ => Complex.exp (LambertDigits.PrimeInputs.eulerLog χ z)) := by
    filter_upwards [hU.mem_nhds hs] with z hz
    exact (LambertDigits.PrimeInputs.exp_eulerLog χ hz).symm
  have hder := (he.hasDerivAt.cexp.congr_of_eventuallyEq heq).deriv
  rw [LambertDigits.PrimeInputs.exp_eulerLog χ hs] at hder
  have hne : χ.LFunction s ≠ 0 := by
    rw [← LambertDigits.PrimeInputs.exp_eulerLog χ hs]
    exact Complex.exp_ne_zero _
  apply (eq_div_iff hne).mpr
  rw [hder]
  ring

theorem hasDerivAt_neg_eulerLog_horizontal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    HasDerivAt (fun u : ℝ => -(LambertDigits.PrimeInputs.eulerLog χ (complexPoint u (-t))))
      (-(lQuotient χ σ (-t))) σ := by
  have hs : 1 < (complexPoint σ (-t)).re := by simpa [complexPoint] using hσ
  have hU : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hE := ((LambertDigits.PrimeInputs.eulerLog_differentiableOn χ).differentiableAt
    (hU.mem_nhds hs)).hasDerivAt
  rw [deriv_eulerLog_eq_lQuotient χ hs] at hE
  have hcomp := hE.comp (σ : ℂ)
    ((hasDerivAt_id (σ : ℂ)).add_const (((-t : ℝ) : ℂ) * Complex.I))
  simpa only [complexPoint, lQuotient, Complex.ofReal_neg, mul_one,
    Function.comp_def, id_eq] using hcomp.fun_neg.comp_ofReal

theorem horizontalLogIntegral_eq_eulerLog_sub {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    horizontalLogIntegral χ t a b =
      LambertDigits.PrimeInputs.eulerLog χ (complexPoint (sigmaBoundary b) (-t)) -
        LambertDigits.PrimeInputs.eulerLog χ (complexPoint (sigmaBoundary a) (-t)) := by
  have hord := sigma_boundary_antitone ha hab
  have hσb := one_lt_sigma_boundary (ha.trans hab)
  have hσ : ∀ σ ∈ uIcc (sigmaBoundary b) (sigmaBoundary a), 1 < σ := by
    intro σ hσ
    rw [uIcc_of_le hord] at hσ
    exact hσb.trans_le hσ.1
  have hU : IsOpen {z : ℂ | 1 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hD : ContinuousOn (deriv (LambertDigits.PrimeInputs.eulerLog χ)) {z : ℂ | 1 < z.re} :=
    ((LambertDigits.PrimeInputs.eulerLog_differentiableOn χ).analyticOnNhd hU).deriv.continuousOn
  have hp : Continuous (fun σ : ℝ => complexPoint σ (-t)) := by
    unfold complexPoint
    fun_prop
  have hm : MapsTo (fun σ : ℝ => complexPoint σ (-t))
      (uIcc (sigmaBoundary b) (sigmaBoundary a)) {z : ℂ | 1 < z.re} := by
    intro σ hmem
    simpa [complexPoint] using hσ σ hmem
  have hc : ContinuousOn (fun σ : ℝ => -(lQuotient χ σ (-t)))
      (uIcc (sigmaBoundary b) (sigmaBoundary a)) := by
    apply (hD.comp hp.continuousOn hm).neg.congr
    intro σ hmem
    exact congrArg (fun z : ℂ => -z)
      (deriv_eulerLog_eq_lQuotient χ (hm hmem)).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ hmem => hasDerivAt_neg_eulerLog_horizontal χ t (hσ σ hmem))
    hc.intervalIntegrable
  simpa only [horizontalLogIntegral, neg_sub_neg] using hFTC

/-- The exact identity; its statement contains no unproved analytic components. -/
theorem horizontal_euler_identity : horizontalEulerIdentity := by
  intro q _ χ t a b ha hab
  have hδa : 0 < 1 / Real.log a := one_div_pos.mpr (log_pos_of_two_le ha)
  have hδb : 0 < 1 / Real.log b :=
    one_div_pos.mpr (log_pos_of_two_le (ha.trans hab))
  have hsa := summable_logEuler_rpow χ t hδa
  have hsb := summable_logEuler_rpow χ t hδb
  have hterms (n : ℕ) : powerEulerTerm χ t a b n =
      LambertDigits.PrimeInputs.logEulerCoeff χ t n * (((n : ℝ) ^ (-(1 / Real.log b)) : ℝ) : ℂ) -
        LambertDigits.PrimeInputs.logEulerCoeff χ t n * (((n : ℝ) ^ (-(1 / Real.log a)) : ℝ) : ℂ) := by
    simp only [powerEulerTerm, powerWeight, neg_div, Complex.ofReal_sub, mul_sub]
  refine ⟨(hsb.sub hsa).congr (fun n => (hterms n).symm), ?_⟩
  rw [horizontalLogIntegral_eq_eulerLog_sub χ t ha hab]
  simp only [sigmaBoundary, eulerLog_horizontal_eq_tsum]
  rw [← hsb.tsum_sub hsa]
  exact tsum_congr (fun n => (hterms n).symm)

#print axioms deriv_eulerLog_eq_lQuotient
#print axioms horizontalLogIntegral_eq_eulerLog_sub
#print axioms horizontal_euler_identity

end LambertDigits.Primes.SiegelWalfisz
