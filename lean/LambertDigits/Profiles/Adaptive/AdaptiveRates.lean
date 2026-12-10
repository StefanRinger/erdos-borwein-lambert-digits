import LambertDigits.Profiles.Adaptive.AdaptiveParameters

/-! # The subexponential comparison cost of the adaptive central radius -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive

/-- Paper: prop:positive (Proposition F.32), every fixed exponential
in u=sqrt(chi) is negligible compared with the available spread exp(chi).
-/
theorem exponentialRadiusCostTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) (K : ℝ) :
    Tendsto (fun Y => exp (K*radius s Y)/availableSpread s Y) atTop (𝓝 0) := by
  have hneg : Tendsto (fun Y => -(chi s Y/2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((chiTendsto hK hs).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hlim := Real.tendsto_exp_atBot.comp hneg
  have hbound : ∀ᶠ Y : ℝ in atTop,
      0 ≤ exp (K*radius s Y)/availableSpread s Y ∧
      exp (K*radius s Y)/availableSpread s Y ≤ exp (-(chi s Y/2)) := by
    filter_upwards [(availableSpreadTendsto hK hs).eventually_gt_atTop 0,
      (chiTendsto hK hs).eventually_ge_atTop 0,
      (radiusTendsto hK hs).eventually_ge_atTop (2*max K 0)] with Y hA hχ hu
    have hu0 : 0 ≤ radius s Y := sqrt_nonneg _
    have huK : 2*K ≤ radius s Y := (mul_le_mul_of_nonneg_left (le_max_left K 0)
      (by norm_num : (0 : ℝ) ≤ 2)).trans hu
    have hsq : (radius s Y)^2 = chi s Y := sq_sqrt hχ
    have hprod := mul_le_mul_of_nonneg_right huK hu0
    have he : K*radius s Y-chi s Y ≤ -(chi s Y/2) := by nlinarith
    refine ⟨div_nonneg (exp_pos _).le hA.le, ?_⟩
    calc
      exp (K*radius s Y)/availableSpread s Y = exp (K*radius s Y-chi s Y) := by
        rw [exp_sub,chi,exp_log hA]
      _ ≤ exp (-(chi s Y/2)) := exp_le_exp.mpr he
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hlim

/-- Paper: prop:positive (Proposition F.32), a rounded O(u+1) comparison length.
-/
def comparisonSteps (K : ℝ) (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  ⌈K*(radius s Y+1)⌉₊

/-- Paper: prop:positive (Proposition F.32), rounding costs only one extra u.
-/
theorem comparisonStepsBound {K : ℝ} (hK : 0 ≤ K) (s : ℕ → ℝ) {Y : ℝ}
    (hu : 1 ≤ radius s Y) :
    (comparisonSteps K s Y : ℝ) ≤ (2*K+1)*radius s Y := by
  have hceil : (comparisonSteps K s Y : ℝ) < K*(radius s Y+1)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hu hK
  nlinarith

/-- Paper: prop:positive (Proposition F.32), the complete comparison
cap 18(2r+1)GQ^r/A₀ vanishes for r=ceil(K(u+1)), with all rounding
and additive-chain costs retained.
-/
theorem comparisonCapTendsto
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {K G Q : ℝ} (hK0 : 0 ≤ K) (hG : 0 ≤ G) (hQ : 1 ≤ Q) :
    Tendsto (fun Y => 18*(2*(comparisonSteps K s Y : ℝ)+1)*G*
      Q^(comparisonSteps K s Y)/availableSpread s Y) atTop (𝓝 0) := by
  have hQpos : 0 < Q := by linarith
  have hlogQ : 0 ≤ log Q := log_nonneg hQ
  let C : ℝ := (1+log Q)*(2*K+1)
  have hlim : Tendsto (fun Y => (54*G)*(exp (C*radius s Y)/availableSpread s Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (exponentialRadiusCostTendsto hK hs C).const_mul (54*G)
  have hbound : ∀ᶠ Y : ℝ in atTop,
      0 ≤ 18*(2*(comparisonSteps K s Y : ℝ)+1)*G*
        Q^(comparisonSteps K s Y)/availableSpread s Y ∧
      18*(2*(comparisonSteps K s Y : ℝ)+1)*G*
        Q^(comparisonSteps K s Y)/availableSpread s Y ≤
        (54*G)*(exp (C*radius s Y)/availableSpread s Y) := by
    filter_upwards [(availableSpreadTendsto hK hs).eventually_gt_atTop 0,
      (radiusTendsto hK hs).eventually_ge_atTop 1] with Y hA hu
    let r : ℕ := comparisonSteps K s Y
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have herr : 2*(r : ℝ)+1 ≤ 3*exp (r : ℝ) := by
      have h := add_one_le_exp (r : ℝ)
      nlinarith
    have hpow : Q^r = exp ((r : ℝ)*log Q) := by
      rw [exp_nat_mul,exp_log hQpos]
    have hstep : (1+log Q)*(r : ℝ) ≤ C*radius s Y := by
      have h := mul_le_mul_of_nonneg_left (comparisonStepsBound hK0 s hu)
        (show 0 ≤ 1+log Q by linarith)
      simpa only [C,mul_assoc] using h
    refine ⟨by positivity, ?_⟩
    have hnumer : 18*(2*(r : ℝ)+1)*G*Q^r ≤ (54*G)*exp (C*radius s Y) := by
      calc
        18*(2*(r : ℝ)+1)*G*Q^r ≤ 18*(3*exp (r : ℝ))*G*Q^r := by
          gcongr
        _ = (54*G)*exp ((1+log Q)*(r : ℝ)) := by
          rw [hpow]
          rw [show (1+log Q)*(r : ℝ) = (r : ℝ)+(r : ℝ)*log Q by ring,exp_add]
          ring
        _ ≤ (54*G)*exp (C*radius s Y) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hstep) (by positivity)
    calc
      _ ≤ ((54*G)*exp (C*radius s Y))/availableSpread s Y :=
        div_le_div_of_nonneg_right hnumer hA.le
      _ = (54*G)*(exp (C*radius s Y)/availableSpread s Y) := by ring
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hlim

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.exponentialRadiusCostTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.comparisonStepsBound
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.comparisonCapTendsto
