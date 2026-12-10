import LambertDigits.Profiles.Adaptive.PositiveAsymptotics

/-! # The real one-increment growth bound and initial B-adic reserve -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive.Adaptive
open PositiveTower
open LambertDigits.Arithmetic.Model.PaperParameter (lambda_tendsto)

/-- Paper: prop:positive (Proposition F.32), the actual slope
inherits exponential growth from one genuine c*sqrt(v) window increment.
-/
theorem slopeExpEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, s v ≤ C*exp (v : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := hK.exponentialGrowth
  have hΓ : 0 < Γ := zero_lt_one.trans_le hK.gammaGeOne
  refine ⟨Γ*(3*C+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,fixedWindowEventually hK.widthPos 0] with v hN hwin
  simp only [Nat.sub_zero] at hwin
  have hlo := (hK.window v hN v (v + 1) le_rfl (Nat.lt_succ_self v) hwin).1
  have hvar : variation ψ v (v + 1) ≤ 3 * C * (2 : ℝ) ^ v := by
    calc
      variation ψ v (v + 1) ≤ |(ψ (v + 1) : ℝ)| + |(ψ v : ℝ)| :=
        abs_sub _ _
      _ ≤ C * (2 : ℝ) ^ (v + 1) + C * (2 : ℝ) ^ v :=
        add_le_add (hbound (v + 1)) (hbound v)
      _ = 3 * C * (2 : ℝ) ^ v := by rw [pow_succ]; ring
  have hdist : ((v + 1 : ℕ) : ℝ) - (v : ℝ) = 1 := by push_cast; ring
  rw [hdist, mul_one] at hlo
  have hslope : s v ≤ Γ * (3 * C * (2 : ℝ) ^ v + 1) := by
    have hh : s v / Γ ≤ 3 * C * (2 : ℝ) ^ v + 1 := by linarith
    have hm := (div_le_iff₀ hΓ).mp hh
    nlinarith
  have htwo : (2 : ℝ) ≤ exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ v ≤ exp (v : ℝ) := by
    simpa only [Real.exp_one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo v
  have hone : 1 ≤ exp (v : ℝ) := Real.one_le_exp_iff.mpr (Nat.cast_nonneg v)
  calc
    s v ≤ Γ * (3 * C * (2 : ℝ) ^ v + 1) := hslope
    _ ≤ Γ * (3 * C * exp (v : ℝ) + exp (v : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity)) hone) hΓ.le
    _ = (Γ * (3 * C + 1)) * exp (v : ℝ) := by ring

/-- Paper: prop:positive (Proposition F.32), the actual slope at
floor(lambda) is at most C*exp(lambda), for both monotonicity directions.
-/
theorem initialSlopeExpLambdaEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, initialSlope s Y ≤ C*exp (lambda Y) := by
  obtain ⟨C,hC,hbound⟩ := slopeExpEventually hK
  refine ⟨C,hC,?_⟩
  filter_upwards [profileIndexTendsto.eventually hbound,
    lambda_tendsto.eventually_ge_atTop 0] with Y hY hlam
  exact hY.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (Nat.floor_le hlam)) hC.le)

/-- Paper: prop:positive (Proposition F.32), the exact ceil(4lambda/log B)
initial reserve has the full stated exponential strength.
-/
theorem initialCutoffWeightBound {B : ℕ} (hB : 2 ≤ B) (Y : ℝ) :
    baseWeight B (initialCutoff B Y) ≤ exp (-4*lambda Y) := by
  have hlog := baseLogPositive hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hc := Nat.le_ceil (4*lambda Y/log (B : ℝ))
  have hmul : 4*lambda Y ≤ log (B : ℝ)*(initialCutoff B Y : ℝ) := by
    have hh := (div_le_iff₀ hlog).mp hc
    change 4*lambda Y ≤ log (B : ℝ)*(⌈4*lambda Y/log (B : ℝ)⌉₊ : ℝ)
    nlinarith
  have hpow : exp (4*lambda Y) ≤ (B : ℝ)^initialCutoff B Y := by
    rw [← rpow_natCast,rpow_def_of_pos hB0]
    exact exp_le_exp.mpr hmul
  calc
    baseWeight B (initialCutoff B Y) ≤ 1/exp (4*lambda Y) :=
      one_div_le_one_div_of_le (exp_pos _) hpow
    _ = exp (-4*lambda Y) := by
      rw [show (-4 : ℝ)*lambda Y = -(4*lambda Y) by ring,exp_neg]
      simp only [one_div]

/-- Paper: prop:positive (Proposition F.32), the actual block
margin power is negligible on the initial lambda reserve scale.
-/
theorem blockMarginPowerBound
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℝ in atTop, (B : ℝ)^blockMargin s Y ≤ exp (lambda Y) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlim := (blockMarginDivLambdaTendsto hK hs).const_mul (log (B : ℝ))
  simp only [mul_zero] at hlim
  filter_upwards [lambda_tendsto.eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with Y hlam hrate
  have hdiv : log (B : ℝ)*(blockMargin s Y : ℝ)/lambda Y < 1 := by
    simpa only [← mul_div_assoc] using hrate
  have hmul : log (B : ℝ)*(blockMargin s Y : ℝ) ≤ lambda Y := by
    have hh := (div_lt_iff₀ hlam).mp hdiv
    linarith
  rw [← rpow_natCast,rpow_def_of_pos hB0]
  exact exp_le_exp.mpr hmul

end LambertDigits.Profiles.Adaptive.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.initialSlopeExpLambdaEventually
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.initialCutoffWeightBound
