import LambertDigits.Additive.PowerOmegaTails

/-! # Uniform extinction of the actual nonlinear high-exponent source loss -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
finite partner cap is O_alpha(exp(alpha*lambda)), with its exponent intact. -/
theorem powerSourceDisplacementCapBound {alpha X : ℝ} (ha : 0≤alpha)
    (hX : 2≤X) (hLambda : 0≤lambda X) :
    (powerSourceDisplacementCap alpha X : ℝ)+1≤
      ((2/log 2)^alpha+1)*exp (alpha*lambda X) := by
  have hX0 : 0<X := by linarith
  have hlogX : 0<log X := log_pos (by linarith)
  have hlog2 : 0<log 2 := log_pos (by norm_num)
  have hN : 1≤⌊2*X⌋₊ := by
    have hh := Nat.floor_mono (show (1 : ℝ)≤2*X by linarith)
    simpa only [Nat.floor_one] using hh
  have hNpos : (0 : ℝ)<⌊2*X⌋₊ := by exact_mod_cast (show 0<⌊2*X⌋₊ by omega)
  have hlog : (Nat.log 2 ⌊2*X⌋₊ : ℝ)≤(2/log 2)*exp (lambda X) := by
    calc
      _ ≤ logb 2 (2*X) := (natLog_le_logb _ _).trans
        (logb_le_logb_of_le (by norm_num) hNpos (Nat.floor_le (by positivity)))
      _ = (log 2+log X)/log 2 := by
        rw [logb,log_mul (by norm_num : (2 : ℝ)≠0) hX0.ne']
      _ ≤ (2*log X)/log 2 := div_le_div_of_nonneg_right
        (by have hh := log_le_log (by norm_num : (0 : ℝ)<2) hX; linarith) hlog2.le
      _ = _ := by rw [lambda,exp_log hlogX]; ring
  have hpow : (powerSourceDisplacementCap alpha X : ℝ)≤(2/log 2)^alpha*exp (alpha*lambda X) := by
    calc
      _ ≤ (Nat.log 2 ⌊2*X⌋₊ : ℝ)^alpha := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ((2/log 2)*exp (lambda X))^alpha := rpow_le_rpow (Nat.cast_nonneg _) hlog ha
      _ = _ := by rw [mul_rpow (by positivity) (exp_pos _).le,←exp_mul]; congr 1; ring
  have hone : 1≤exp (alpha*lambda X) := one_le_exp (mul_nonneg ha hLambda)
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
source-tail majorant tends to zero by the already proved Mertens and
prime-factor moment bounds, with no additive-shift assumption. -/
theorem powerHighExponentMajorantTendsto {alpha : ℝ} (ha : 0<alpha) :
    Tendsto (powerHighExponentMajorant alpha) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := LambertDigits.Arithmetic.Model.PaperArray.primeReciprocal_threeY_upper
  let A : ℝ := C/2+momentError (3/2)
  let B : ℝ := 4*((2/log 2)^alpha+1)*exp A
  have hlim : Tendsto (fun X => B*exp (-(lambda X/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (lambda_tendsto.atTop_div_const (by norm_num : (0 : ℝ)<2))).const_mul B
  apply squeeze_zero' (by
    filter_upwards [] with X
    unfold powerHighExponentMajorant
    positivity) ?_ hlim
  filter_upwards [hC,eventually_ge_atTop (2 : ℝ),lambda_tendsto.eventually_ge_atTop 0]
    with X hCX hX hLambda
  have hcap := powerSourceDisplacementCapBound ha.le hX hLambda
  have hK : (3*alpha+4)*lambda X≤(Nonlinear.exponentCap alpha X : ℝ) := Nat.le_ceil _
  have hlogz : (1/3 : ℝ)≤log (3/2) := by
    have hh := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ)<3/2)
    norm_num at hh
    exact hh
  have hmul := mul_le_mul_of_nonneg_right hlogz
    (Nat.cast_nonneg (Nonlinear.exponentCap alpha X) : (0 : ℝ)≤Nonlinear.exponentCap alpha X)
  have hexp : alpha*lambda X+log (3/2)*(-(Nonlinear.exponentCap alpha X : ℝ))+
      (1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2)≤A-lambda X/2 := by
    dsimp [A]
    change primeReciprocal (3*X)≤lambda X+C at hCX
    nlinarith
  calc
    powerHighExponentMajorant alpha X ≤
        4*(((2/log 2)^alpha+1)*exp (alpha*lambda X))*
          (3/2 : ℝ)^(-(Nonlinear.exponentCap alpha X : ℝ))*
          exp ((1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2)) := by
      unfold powerHighExponentMajorant
      gcongr
    _ = 4*((2/log 2)^alpha+1)*exp (alpha*lambda X+
        log (3/2)*(-(Nonlinear.exponentCap alpha X : ℝ))+
        (1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2)) := by
      rw [rpow_def_of_pos (by norm_num : (0 : ℝ)<3/2)]
      simp_rw [exp_add]
      ring
    _ ≤ 4*((2/log 2)^alpha+1)*exp (A-lambda X/2) := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp)
      positivity
    _ = B*exp (-(lambda X/2)) := by
      dsimp [B]
      rw [sub_eq_add_neg,exp_add]
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
ordered bad-source loss vanishes uniformly on every real inner scale. -/
theorem powerHighExponentLossUniform {alpha : ℝ} (ha : 0<alpha)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      2*((powerSourceDisplacementCap alpha X : ℝ)+1)*
        (((sample u).filter (fun n => Nonlinear.exponentCap alpha X<omega n)).card : ℝ)/u≤ε := by
  filter_upwards [(powerHighExponentMajorantTendsto ha).eventually (ge_mem_nhds hε),
    tendsto_sqrt_atTop.eventually_ge_atTop 1] with X hbound hsqrt
  intro u hu
  exact (powerHighExponentLossLe alpha (hsqrt.trans hu.1) hu.2).trans hbound

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerHighExponentLossUniform
