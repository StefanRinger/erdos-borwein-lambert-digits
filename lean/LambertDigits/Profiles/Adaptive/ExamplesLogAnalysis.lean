import LambertDigits.Profiles.Adaptive.ExamplesPowerAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Logarithmic examples: analysis on square-root windows

The calculus estimates do not assume a normality conclusion.
-/
noncomputable section
open Filter Real Set
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: cor:sqrt (Corollary 8.3). The product rule, with an explicitly positive argument. -/
theorem xLogXHasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * log y) (log x + 1) x := by
  have hd := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
  have hfun : (id * log : ℝ → ℝ) = (fun y : ℝ => y * log y) := by
    funext y
    rfl
  rw [hfun] at hd
  simpa only [id_eq, one_mul, mul_inv_cancel₀ hx.ne', add_comm] using hd

/-- Paper: cor:sqrt (Corollary 8.3), analytic example adapter. -/
theorem xLogXDeriv {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ => y * log y) x = log x + 1 :=
  (xLogXHasDerivAt hx).deriv

/-- Paper: cor:sqrt (Corollary 8.3). Already N=1 and G=2 satisfy the exact directed profile hypothesis. -/
theorem xLogXSmooth : SmoothProfile (fun x : ℝ => x * log x) 1 1 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    exact (xLogXHasDerivAt (by norm_num at hx; linarith)).differentiableAt
  · intro x hx
    have hx1 : (1 : ℝ) ≤ x := by simpa only [Nat.cast_one] using hx
    rw [xLogXDeriv (lt_of_lt_of_le zero_lt_one hx1)]
    linarith [Real.log_nonneg hx1]
  · intro x x' hx hx' hwindow
    simp only [one_mul] at hwindow
    have hx1 : (1 : ℝ) ≤ x := by simpa only [Nat.cast_one] using hx
    have hx'1 : (1 : ℝ) ≤ x' := by simpa only [Nat.cast_one] using hx'
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hx'0 : 0 < x' := lt_of_lt_of_le zero_lt_one hx'1
    have hp : sqrt x ≤ x := (Real.sqrt_le_iff).mpr ⟨hx0.le, by nlinarith⟩
    have hxx' : x' ≤ 2 * x := by
      have hleft := (abs_le.mp hwindow).1
      linarith
    have hlog : log x' ≤ log (2 * x) := Real.log_le_log hx'0 hxx'
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne'] at hlog
    have htwo : log (2 : ℝ) ≤ 1 := by
      calc
        log (2 : ℝ) ≤ (2 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        _ = 1 := by norm_num
    rw [xLogXDeriv hx0, xLogXDeriv hx'0]
    linarith [Real.log_nonneg hx1]

/-- Paper: cor:sqrt (Corollary 8.3). Comparison from below with sqrt(x) establishes the required limit. -/
theorem xLogXSpread :
    Tendsto (fun x : ℝ => deriv (fun y : ℝ => y * log y) x * sqrt x)
      atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [xLogXDeriv (lt_of_lt_of_le zero_lt_one hx)]
  have hlog : 1 ≤ log x + 1 := by linarith [Real.log_nonneg hx]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg x)

/-- Paper: cor:sqrt (Corollary 8.3). The chain rule for log(1+x), without an endpoint problem at x=0. -/
theorem logOneAddHasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x := by
  exact ((hasDerivAt_id x).const_add 1).log (by
    change 1 + x ≠ 0
    linarith)

/-- Paper: cor:sqrt (Corollary 8.3), analytic example adapter. -/
theorem logOneAddDeriv {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y : ℝ => log (1 + y)) x = 1 / (1 + x) :=
  (logOneAddHasDerivAt hx).deriv

/-- Paper: cor:sqrt (Corollary 8.3). The existing half-threshold geometry
controls the decreasing positive derivative in exactly the required
comparison direction. -/
theorem logOneAddSmooth :
    ∃ N : ℕ, SmoothProfile (fun x : ℝ => log (1 + x)) N 1 2 := by
  obtain ⟨N, hN⟩ := rootWindowHalfScale
  refine ⟨N, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    exact (logOneAddHasDerivAt (hN x hx).1.le).differentiableAt
  · intro x hx
    have hx0 : 0 < x := (hN x hx).1
    rw [logOneAddDeriv hx0.le]
    exact div_pos zero_lt_one (by linarith)
  · intro x x' hx hx' hwindow
    simp only [one_mul] at hwindow
    have hx0 := (hN x hx).1
    have hx'0 := (hN x' hx').1
    have hhalf : x / 2 ≤ x' := by
      have hright := (abs_le.mp (hwindow.trans (hN x hx).2)).2
      linarith
    rw [logOneAddDeriv hx0.le, logOneAddDeriv hx'0.le]
    calc
      1 / (1 + x') ≤ 2 / (1 + x) :=
        (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
      _ = 2 * (1 / (1 + x)) := by ring

/-- Paper: cor:sqrt (Corollary 8.3). An explicit uniform bound on the derivative spread. -/
theorem logOneAddSpreadLeOne {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y : ℝ => log (1 + y)) x * sqrt x ≤ 1 := by
  rw [logOneAddDeriv hx]
  have hroot : sqrt x ≤ 1 + x := (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  calc
    1 / (1 + x) * sqrt x = sqrt x / (1 + x) := by ring
    _ ≤ 1 := (div_le_one (by linarith)).mpr hroot

/-- Paper: cor:sqrt (Corollary 8.3). Analytic properties of the actual extra
factor. All bounds hold beyond one common natural-number threshold. -/
structure SlowRootFactor (L : ℝ → ℝ) (N : ℕ) : Prop where
  differentiable : ∀ x : ℝ, (N : ℝ) ≤ x → DifferentiableAt ℝ L x
  oneLe : ∀ x : ℝ, (N : ℝ) ≤ x → 1 ≤ L x
  slope : ∀ x : ℝ, (N : ℝ) ≤ x →
    0 ≤ x * deriv L x ∧ x * deriv L x ≤ 1
  monotone : MonotoneOn L (Set.Ici (N : ℝ))
  doubling : ∀ x : ℝ, (N : ℝ) ≤ x → L (2 * x) ≤ 2 * L x
  diverges : Tendsto L atTop atTop

/-- Paper: cor:sqrt (Corollary 8.3). The product rule for the actual square-root profile. -/
theorem rootProfileDerivativeTimesRoot {L : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hL : DifferentiableAt ℝ L x) :
    deriv (fun y : ℝ => sqrt y * L y) x * sqrt x =
      L x / 2 + x * deriv L x := by
  have hd := (Real.hasDerivAt_sqrt hx.ne').mul hL.hasDerivAt
  change HasDerivAt (fun y : ℝ => sqrt y * L y)
    (1 / (2 * sqrt x) * L x + sqrt x * deriv L x) x at hd
  rw [hd.deriv]
  have hsqrt : sqrt x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hsq := congrArg (fun t : ℝ => t * deriv L x) (sq_sqrt hx.le)
  field_simp [hsqrt]
  nlinarith

/-- Paper: cor:sqrt (Corollary 8.3). The same derivative in the quotient form used for the profile comparison. -/
theorem rootProfileDeriv {L : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hL : DifferentiableAt ℝ L x) :
    deriv (fun y : ℝ => sqrt y * L y) x =
      (L x / 2 + x * deriv L x) / sqrt x :=
  (eq_div_iff (sqrt_pos.mpr hx).ne').mpr
    (rootProfileDerivativeTimesRoot hx hL)

/-- Paper: cor:sqrt (Corollary 8.3). The full directed smoothness comparison
on the actual windows; the constant is independent of the slowly growing factor. -/
theorem rootProfileSmooth {L : ℝ → ℝ} {N : ℕ}
    (hL : SlowRootFactor L N) :
    ∃ M : ℕ, SmoothProfile (fun x : ℝ => sqrt x * L x) M 1 12 := by
  obtain ⟨Nw, hNw⟩ := rootWindowHalfScale
  let M : ℕ := max N Nw
  have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_max_left N Nw
  have hNwM : (Nw : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_max_right N Nw
  refine ⟨M, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    exact (Real.hasDerivAt_sqrt (hNw x (hNwM.trans hx)).1.ne').differentiableAt.mul
      (hL.differentiable x (hNM.trans hx))
  · intro x hx
    have hxN := hNM.trans hx
    have hx0 := (hNw x (hNwM.trans hx)).1
    rw [rootProfileDeriv hx0 (hL.differentiable x hxN)]
    apply div_pos _ (sqrt_pos.mpr hx0)
    linarith [hL.oneLe x hxN, (hL.slope x hxN).1]
  · intro x x' hx hx' hdist
    simp only [one_mul] at hdist
    have hxN := hNM.trans hx
    have hx'N := hNM.trans hx'
    have hx0 := (hNw x (hNwM.trans hx)).1
    have hx'0 := (hNw x' (hNwM.trans hx')).1
    have hhalf : x / 2 ≤ x' := by
      have := (abs_le.mp (hdist.trans (hNw x (hNwM.trans hx)).2)).2
      linarith
    have hdouble : x' ≤ 2 * x := by
      have := (abs_le.mp (hdist.trans (hNw x (hNwM.trans hx)).2)).1
      linarith
    have htwoNx : (N : ℝ) ≤ 2 * x := by linarith
    have hLcompare : L x' ≤ 2 * L x :=
      (hL.monotone hx'N htwoNx hdouble).trans (hL.doubling x hxN)
    have hnum0 : 0 ≤ L x / 2 + x * deriv L x := by
      linarith [hL.oneLe x hxN, (hL.slope x hxN).1]
    have hnum : L x' / 2 + x' * deriv L x' ≤
        4 * (L x / 2 + x * deriv L x) := by
      linarith [hL.oneLe x hxN, (hL.slope x hxN).1,
        (hL.slope x' hx'N).2]
    have hroot : sqrt x ≤ 2 * sqrt x' := by
      apply (sq_le_sq₀ (sqrt_nonneg x) (by positivity : 0 ≤ 2 * sqrt x')).mp
      rw [mul_pow, sq_sqrt hx0.le, sq_sqrt hx'0.le]
      nlinarith
    rw [rootProfileDeriv hx'0 (hL.differentiable x' hx'N),
      rootProfileDeriv hx0 (hL.differentiable x hxN), ← mul_div_assoc]
    apply (div_le_div_iff₀ (sqrt_pos.mpr hx'0) (sqrt_pos.mpr hx0)).mpr
    calc
      (L x' / 2 + x' * deriv L x') * sqrt x ≤
          (4 * (L x / 2 + x * deriv L x)) * sqrt x :=
        mul_le_mul_of_nonneg_right hnum (sqrt_nonneg x)
      _ ≤ (4 * (L x / 2 + x * deriv L x)) * (2 * sqrt x') :=
        mul_le_mul_of_nonneg_left hroot (mul_nonneg (by norm_num) hnum0)
      _ ≤ (12 * (L x / 2 + x * deriv L x)) * sqrt x' := by
        nlinarith [mul_nonneg hnum0 (sqrt_nonneg x')]

/-- Paper: cor:sqrt (Corollary 8.3). The spread is at least L/2 and therefore diverges. -/
theorem rootProfileSpread {L : ℝ → ℝ} {N : ℕ}
    (hL : SlowRootFactor L N) :
    Tendsto (fun x : ℝ => deriv (fun y : ℝ => sqrt y * L y) x * sqrt x)
      atTop atTop := by
  have hhalf : Tendsto (fun x : ℝ => L x / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hL.diverges
  apply tendsto_atTop_mono' atTop _ hhalf
  filter_upwards [eventually_ge_atTop (max (N : ℝ) 1)] with x hx
  have hxN : (N : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx)
  rw [rootProfileDerivativeTimesRoot hx0 (hL.differentiable x hxN)]
  linarith [(hL.slope x hxN).1]

/-- Paper: cor:sqrt (Corollary 8.3), analytic example adapter. -/
theorem shiftedLogSlowRootFactor (c : ℝ) (hc : 1 ≤ c) :
    SlowRootFactor (fun x => log (c+x)) ⌈exp 1⌉₊ := by
  have hxbound (x : ℝ) (hx : (⌈exp 1⌉₊ : ℝ) ≤ x) : exp 1 ≤ x ∧ 2 ≤ x := by
    have he : exp 1 ≤ x := (Nat.le_ceil (exp 1)).trans hx
    exact ⟨he, by linarith [Real.add_one_le_exp (1 : ℝ)]⟩
  have hpos (x : ℝ) (hx : (⌈exp 1⌉₊ : ℝ) ≤ x) : 0 < c+x := by
    have hb := hxbound x hx
    linarith
  have hd (x : ℝ) (hx : (⌈exp 1⌉₊ : ℝ) ≤ x) :
      HasDerivAt (fun y => log (c+y)) (c+x)⁻¹ x := by
    simpa only [zero_add, one_div, Pi.add_apply, id_eq] using
      (((hasDerivAt_const x c).add (hasDerivAt_id x)).log (hpos x hx).ne')
  have hshift : Tendsto (fun x : ℝ => c+x) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x ≤ c+x; linarith) tendsto_id
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hd x hx).differentiableAt
  · intro x hx
    calc
      1 = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log (c+x) := Real.log_le_log (Real.exp_pos 1)
        (by have hb := hxbound x hx; linarith)
  · intro x hx
    rw [(hd x hx).deriv]
    have hx0 : 0 ≤ x := by have hb := hxbound x hx; linarith
    constructor
    · exact mul_nonneg hx0 (inv_nonneg.mpr (hpos x hx).le)
    · calc
        x * (c+x)⁻¹ ≤ (c+x) * (c+x)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (hpos x hx).le)
        _ = 1 := mul_inv_cancel₀ (hpos x hx).ne'
  · intro x hx y hy hxy
    exact Real.log_le_log (hpos x hx) (add_le_add le_rfl hxy)
  · intro x hx
    have hb := hxbound x hx
    have hquad : c+2*x ≤ (c+x)*(c+x) := by nlinarith [sq_nonneg (c+x-1)]
    have hm := Real.log_le_log (by linarith : 0 < c+2*x) hquad
    rw [Real.log_mul (hpos x hx).ne' (hpos x hx).ne'] at hm
    linarith
  · exact Real.tendsto_log_atTop.comp hshift

/-- Paper: cor:sqrt (Corollary 8.3), analytic example adapter. -/
theorem shiftedLogLogSlowRootFactor (c : ℝ)
    (hc : exp (exp 1) ≤ c) :
    SlowRootFactor (fun x => log (log (c+x))) 0 := by
  have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hc2 : 2 ≤ c := by linarith [Real.add_one_le_exp (exp 1)]
  have hpos (x : ℝ) (hx : (0 : ℝ) ≤ x) : 0 < c+x := by linarith
  have hlog (x : ℝ) (hx : (0 : ℝ) ≤ x) : exp 1 ≤ log (c+x) := by
    calc
      exp 1 = log (exp (exp 1)) := (Real.log_exp (exp 1)).symm
      _ ≤ log (c+x) := Real.log_le_log (Real.exp_pos (exp 1)) (by linarith)
  have hone (x : ℝ) (hx : (0 : ℝ) ≤ x) : 1 ≤ log (log (c+x)) := by
    calc
      1 = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log (log (c+x)) := Real.log_le_log (Real.exp_pos 1) (hlog x hx)
  have hlogpos (x : ℝ) (hx : (0 : ℝ) ≤ x) : 0 < log (c+x) :=
    (Real.exp_pos 1).trans_le (hlog x hx)
  have hd (x : ℝ) (hx : (0 : ℝ) ≤ x) :
      HasDerivAt (fun y => log (log (c+y))) ((c+x)⁻¹ / log (c+x)) x := by
    have hi : HasDerivAt (fun y => log (c+y)) (c+x)⁻¹ x := by
      simpa only [zero_add, one_div, Pi.add_apply, id_eq] using
        (((hasDerivAt_const x c).add (hasDerivAt_id x)).log (hpos x hx).ne')
    exact hi.log (hlogpos x hx).ne'
  have hshift : Tendsto (fun x : ℝ => c+x) atTop atTop :=
    tendsto_atTop_mono (fun x => by change x ≤ c+x; linarith) tendsto_id
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    norm_num only [Nat.cast_zero] at hx
    exact (hd x hx).differentiableAt
  · intro x hx
    norm_num only [Nat.cast_zero] at hx
    exact hone x hx
  · intro x hx
    norm_num only [Nat.cast_zero] at hx
    rw [(hd x hx).deriv]
    have hfrac0 : 0 ≤ x/(c+x) := div_nonneg hx (hpos x hx).le
    have hfrac1 : x/(c+x) ≤ 1 := (div_le_one (hpos x hx)).mpr (by linarith)
    have hfrac2 : x/(c+x)/log (c+x) ≤ 1 :=
      (div_le_one (hlogpos x hx)).mpr (hfrac1.trans (by have hh := hlog x hx; linarith))
    simpa only [div_eq_mul_inv, mul_assoc] using
      And.intro (div_nonneg hfrac0 (hlogpos x hx).le) hfrac2
  · intro x hx y hy hxy
    norm_num only [Set.mem_Ici, Nat.cast_zero] at hx hy
    exact Real.log_le_log (hlogpos x hx)
      (Real.log_le_log (hpos x hx) (add_le_add le_rfl hxy))
  · intro x hx
    norm_num only [Nat.cast_zero] at hx
    have hquad : c+2*x ≤ (c+x)*(c+x) := by nlinarith [sq_nonneg (c+x-1)]
    have hinner := Real.log_le_log (by linarith : 0 < c+2*x) hquad
    rw [Real.log_mul (hpos x hx).ne' (hpos x hx).ne'] at hinner
    have houter := Real.log_le_log (hlogpos (2*x) (by positivity))
      (show log (c+2*x) ≤ 2*log (c+x) by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (hlogpos x hx).ne'] at houter
    have htwo : log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hone x hx]
  · exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hshift)

end LambertDigits.Profiles.Adaptive
