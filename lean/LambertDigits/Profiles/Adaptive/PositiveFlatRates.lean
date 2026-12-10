import LambertDigits.Profiles.Adaptive.PositiveCentralCap

/-! # The short flat-scale comparison and its subpower cost -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the flat comparison radius.
-/
def flatRadius (Y : ℝ) : ℝ := sqrt (log (nu Y))

/-- Paper: prop:positive (Proposition F.32), a rounded O_c(1+sqrt(log nu)) count.
-/
def flatSteps (c Y : ℝ) : ℕ := ⌈(48/c)*(flatRadius Y+1)⌉₊

/-- Paper: prop:positive (Proposition F.32), the actual flat comparison factor.
-/
def flatFactor (c Γ Y : ℝ) : ℝ := Γ*(2*Γ^2)^(flatSteps c Y)

/-- Paper: prop:positive (Proposition F.32), the rounded remainder threshold d₀.
-/
def flatRestBound (Y : ℝ) : ℕ := ⌈nu Y^3⌉₊

/-- Paper: prop:positive (Proposition F.32), the literal good-count radius t₀.
-/
def flatCountRadius (Y : ℝ) : ℝ := 4*sqrt (lambda Y*log (nu Y))

/-- Paper: prop:positive (Proposition F.32), the flat comparison radius diverges.
-/
theorem flatRadiusTendsto : Tendsto flatRadius atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp nu_tendsto)

/-- Paper: prop:positive (Proposition F.32), the rounded step count
retains its stated square-root logarithmic order.
-/
theorem flatStepsBound {c Y : ℝ} (hc : 0 < c) (hY : 1 ≤ flatRadius Y) :
    (flatSteps c Y : ℝ) ≤ (96/c+1)*flatRadius Y := by
  have hK : 0 ≤ 48/c := div_nonneg (by norm_num) hc.le
  have hceil : (flatSteps c Y : ℝ) < (48/c)*(flatRadius Y+1)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hY hK
  have heq : 2*(48/c)+1 = 96/c+1 := by ring
  rw [← heq]
  nlinarith

/-- Paper: prop:positive (Proposition F.32), F_f=nu^(o(1)), with
every positive power bound proved through all real scales.
-/
theorem flatFactorSubpower {c Γ ε : ℝ} (hc : 0 < c) (hΓ : 1 ≤ Γ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, flatFactor c Γ Y ≤ (nu Y)^ε := by
  let Q : ℝ := 2*Γ^2
  let C : ℝ := log Γ+(96/c+1)*log Q
  have hΓpos : 0 < Γ := by linarith
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
  have hQpos : 0 < Q := by linarith
  have hlogΓ : 0 ≤ log Γ := log_nonneg hΓ
  have hlogQ : 0 ≤ log Q := log_nonneg hQ
  filter_upwards [flatRadiusTendsto.eventually_ge_atTop 1,
    flatRadiusTendsto.eventually_ge_atTop (C/ε),nu_tendsto.eventually_ge_atTop 1]
      with Y hrad hlarge hnu
  have hnuPos : 0 < nu Y := by linarith
  have hrad0 : 0 ≤ flatRadius Y := sqrt_nonneg _
  have hr := mul_le_mul_of_nonneg_right (flatStepsBound hc hrad) hlogQ
  have hΓr := mul_le_mul_of_nonneg_left hrad hlogΓ
  have hlogBound : log Γ+(flatSteps c Y : ℝ)*log Q ≤ C*flatRadius Y := by
    dsimp [C]
    nlinarith
  have hC : C ≤ ε*flatRadius Y := by
    have h := (div_le_iff₀ hε).mp hlarge
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hC hrad0
  have hsq : flatRadius Y^2 = log (nu Y) := sq_sqrt (log_nonneg hnu)
  calc
    flatFactor c Γ Y = exp (log Γ+(flatSteps c Y : ℝ)*log Q) := by
      rw [exp_add,exp_nat_mul,exp_log hΓpos,exp_log hQpos]
      rfl
    _ ≤ exp (ε*log (nu Y)) := exp_le_exp.mpr (by nlinarith)
    _ = (nu Y)^ε := by rw [rpow_def_of_pos hnuPos]; congr 1; ring

/-- Paper: prop:positive (Proposition F.32), the actual rounded d₀
lies between nu cubed and twice nu cubed.
-/
theorem flatRestBoundBounds {Y : ℝ} (hnu : 1 ≤ nu Y) :
    nu Y^3 ≤ (flatRestBound Y : ℝ) ∧ (flatRestBound Y : ℝ) ≤ 2*nu Y^3 := by
  have hpow : 1 ≤ nu Y^3 := one_le_pow₀ hnu
  have hceil : (flatRestBound Y : ℝ) < nu Y^3+1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨Nat.le_ceil _,by linarith⟩

/-- Paper: prop:positive (Proposition F.32), every fixed logarithmic
power is negligible compared with a positive power of lambda.
-/
theorem logPowerOverLambdaPowerTendsto (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y => nu Y^k/(lambda Y)^a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast,Function.comp_def,nu,lambda,LambertDigits.Arithmetic.Model.PaperParameter.nu]
    using h.comp lambda_tendsto

/-- Paper: prop:positive (Proposition F.32), the comparison factor
times the flat slope and every allowed remainder is strictly below one.
The flat branch may alternate arbitrarily with steep scales.
-/
theorem flatUnitVariationEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ (lambda Y)^(-1/4 : ℝ) →
      ∀ r : ℕ, r ≤ flatRestBound Y →
        flatFactor c Γ Y*initialSlope s Y*(r : ℝ)+1 < 2 := by
  have hsmall := ((logPowerOverLambdaPowerTendsto 4
    (by norm_num : (0 : ℝ) < 1/4)).const_mul 2).eventually
      (gt_mem_nhds (by norm_num : 2*(0 : ℝ) < 1))
  filter_upwards [hsmall,flatFactorSubpower hK.widthPos hK.gammaGeOne
    (by norm_num : (0 : ℝ) < 1),initialSlopeNonneg hK,
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1]
      with Y hsmall hF hsY hlam hnu
  intro hflat r hr
  have hF' : flatFactor c Γ Y ≤ nu Y := by simpa only [rpow_one] using hF
  have hrR : (r : ℝ) ≤ 2*nu Y^3 :=
    (show (r : ℝ) ≤ flatRestBound Y by exact_mod_cast hr).trans (flatRestBoundBounds hnu).2
  have hnu0 : 0 ≤ nu Y := by linarith
  have hlam0 : 0 ≤ lambda Y := by linarith
  have hpower : (lambda Y)^(-1/4 : ℝ) = ((lambda Y)^(1/4 : ℝ))⁻¹ := by
    simpa only [neg_div] using rpow_neg hlam0 (1/4 : ℝ)
  have hbound : flatFactor c Γ Y*initialSlope s Y*(r : ℝ) < 1 := by
    calc
      _ ≤ nu Y*initialSlope s Y*(r : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF' hsY) (Nat.cast_nonneg r)
      _ ≤ nu Y*(lambda Y)^(-1/4 : ℝ)*(r : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hflat hnu0) (Nat.cast_nonneg r)
      _ ≤ nu Y*(lambda Y)^(-1/4 : ℝ)*(2*nu Y^3) :=
        mul_le_mul_of_nonneg_left hrR (mul_nonneg hnu0 (rpow_nonneg hlam0 _))
      _ = 2*(nu Y^4/(lambda Y)^(1/4 : ℝ)) := by rw [hpower]; ring
      _ < 1 := hsmall
  linarith

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatFactorSubpower
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.flatUnitVariationEventually
