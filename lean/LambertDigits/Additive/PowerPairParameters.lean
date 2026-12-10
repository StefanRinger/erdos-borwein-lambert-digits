import LambertDigits.Additive.PowerPairExpansion
import LambertDigits.Additive.NonlinearParameters
import LambertDigits.Collision.GlobalMertens

/-! # The real outer scale and the actual nonlinear exponent gaps -/
noncomputable section
open Filter Finset Real LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the shared
paper exponent cap has a fixed linear bound at every sufficiently large scale. -/
theorem powerExponentCapLinear {alpha : ℝ} (ha : 1/2<alpha) {X : ℝ}
    (hX : 1≤lambda X) :
    (Nonlinear.exponentCap alpha X : ℝ)+1≤(3*alpha+6)*lambda X := by
  have hnon : 0≤(3*alpha+4)*lambda X := by positivity
  have hh := Nat.ceil_lt_add_one hnon
  change (Nonlinear.exponentCap alpha X : ℝ)<(3*alpha+4)*lambda X+1 at hh
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
number of retained exponent pairs is O_alpha(lambda²), with an explicit constant. -/
theorem powerExponentPairCardBound {alpha : ℝ} (ha : 1/2<alpha) {X : ℝ}
    (hX : 1≤lambda X) :
    ((powerExponentPairs alpha (Nonlinear.exponentCap alpha X)).card : ℝ)≤
      (3*alpha+6)^2*(lambda X)^2 := by
  have hh : ((powerExponentPairs alpha (Nonlinear.exponentCap alpha X)).card : ℝ)≤
      ((Nonlinear.exponentCap alpha X : ℝ)+1)^2 := by
    exact_mod_cast powerExponentPairsCardLe alpha (Nonlinear.exponentCap alpha X)
  exact hh.trans (by
    calc
      _ ≤ ((3*alpha+6)*lambda X)^2 := pow_le_pow_left₀ (by positivity) (powerExponentCapLinear ha hX) 2
      _ = _ := by ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every actual
nonlinear gap is eventually below lambda^4, hence within the existing sieve diameter. -/
theorem powerPairGapPolynomialEventually {alpha : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3) :
    ∀ᶠ X : ℝ in atTop, ∀kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X),
      (powerPairGap alpha kl : ℝ)≤lambda X^4 := by
  filter_upwards [lambda_tendsto.eventually_ge_atTop (max 1 ((3*alpha+6)^3))]
    with X hX kl hkl
  have hLambda1 : 1≤lambda X := (le_max_left _ _).trans hX
  have hLambdaA : (3*alpha+6)^3≤lambda X := (le_max_right _ _).trans hX
  have hk := (powerExponentPairBounds hkl).1
  have hk1 : 1≤kl.1 := by
    by_contra hn
    have hz : kl.1=0 := by omega
    have hp := (mem_filter.mp hkl).2
    have hzero : powerValue alpha 0=0 := by
      simp [powerValue,Real.zero_rpow (by linarith : alpha≠0)]
    rw [hz,hzero] at hp
    omega
  have hkR : (kl.1 : ℝ)≤(3*alpha+6)*lambda X :=
    (Nat.cast_le.mpr hk).trans (by linarith [powerExponentCapLinear ha hLambda1])
  calc
    (powerPairGap alpha kl : ℝ) ≤ powerValue alpha kl.1 :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    _ ≤ (kl.1 : ℝ)^alpha := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ (kl.1 : ℝ)^3 := by
      simpa only [Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) ha3.le
    _ ≤ ((3*alpha+6)*lambda X)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 3
    _ = (3*alpha+6)^3*lambda X^3 := by ring
    _ ≤ lambda X*lambda X^3 := mul_le_mul_of_nonneg_right hLambdaA (by positivity)
    _ = lambda X^4 := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), any fixed
lambda power is negligible compared with the inner source lower endpoint. -/
theorem lambdaPowerOverSqrtTendsto (m : ℕ) :
    Tendsto (fun X : ℝ => lambda X^m/sqrt X) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (by norm_num : (0 : ℝ)<1/2)).tendsto_div_nhds_zero
  have hlog : Tendsto (fun X : ℝ => log X^m/sqrt X) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,Real.sqrt_eq_rpow] using hh
  apply squeeze_zero' ?_ ?_ hlog
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hX
    exact div_nonneg (pow_nonneg hX _) (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ),lambda_tendsto.eventually_ge_atTop 0]
      with X hX hLambda
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    exact pow_le_pow_left₀ hLambda (log_le_self (log_pos hX).le) m

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all fixed
polynomially many exponent tests are absorbed by the AS exponential rate. -/
theorem lambdaPowerExpTendsto (m : ℕ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun X : ℝ => lambda X^m*exp (-a*sqrt (lambda X))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*m : ℕ) : ℝ) a ha).comp
    sqrt_lambda_tendsto
  apply ht.congr'
  filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hX
  simp only [Function.comp_apply,Real.rpow_natCast]
  rw [pow_mul,Real.sq_sqrt hX]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
positive gaps lie in both the AS shift range and the real source range. -/
theorem powerPairGapRangesEventually {alpha a : ℝ} (ha : 1/2<alpha)
    (ha3 : alpha<3) (haPos : 0<a) :
    ∀ᶠ X : ℝ in atTop, ∀kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X),
      (powerPairGap alpha kl : ℝ)<lambda X^12 ∧
      (powerPairGap alpha kl : ℝ)≤sqrt X ∧
      (powerPairGap alpha kl : ℝ)≤exp (a*sqrt (lambda X)) := by
  have hsqrt := (lambdaPowerOverSqrtTendsto 4).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  have hexp := (lambdaPowerExpTendsto 4 haPos).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  filter_upwards [powerPairGapPolynomialEventually ha ha3,hsqrt,hexp,
    eventually_gt_atTop (0 : ℝ),lambda_tendsto.eventually_ge_atTop 2]
    with X hgap hs he hX hLambda kl hkl
  have hg := hgap kl hkl
  refine ⟨hg.trans_lt (pow_lt_pow_right₀ (by linarith : 1<lambda X) (by decide : (4 : ℕ)<12)),
    hg.trans ((div_le_one (sqrt_pos.mpr hX)).mp hs.le),?_⟩
  rw [neg_mul,exp_neg] at he
  have hi := (mul_inv_lt_iff₀ (exp_pos (a*sqrt (lambda X)))).mp he
  exact hg.trans (by simpa using hi.le)

end LambertDigits.Additive
