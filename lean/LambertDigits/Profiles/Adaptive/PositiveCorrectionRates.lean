import LambertDigits.Profiles.Adaptive.PositiveCorrectionEntropy

/-! # Explicit decay of the rare correction cost

Selective copy of the profile-independent correction-rate block.
The estimate p=O(nu^-2) and the true first moment M=O(exp(nu))
prove the logarithmic entropy cost instead of assuming its decay.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.PositiveEntropy

/-- Paper: prop:positive (Proposition F.32), the explicit rare correction rate.
-/
theorem logOneAddBoundFromExp {M A ν : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hν : 0 ≤ ν) (hMA : M ≤ A * exp ν) :
    log (1 + M) ≤ log (1 + A) + ν := by
  have he : 1 ≤ exp ν := one_le_exp_iff.mpr hν
  have harg : 1 + M ≤ (1 + A) * exp ν := by nlinarith
  have hlog := log_le_log (by positivity : 0 < 1 + M) harg
  rw [log_mul (by positivity : 1 + A ≠ 0) (exp_ne_zero ν), log_exp] at hlog
  exact hlog

/-- Paper: prop:positive (Proposition F.32), the explicit rare correction rate.
-/
theorem flatLogMomentBound {p M ν A C : ℝ}
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hA : 0 ≤ A) (hν : 1 ≤ ν)
    (hpC : p ≤ C / ν ^ 2) (hMA : M ≤ A * exp ν) :
    p * log (1 + M) ≤ C * log (1 + A) / ν ^ 2 + C / ν := by
  have hν0 : 0 < ν := by linarith
  have hlog := logOneAddBoundFromExp hM hA hν0.le hMA
  have hright : 0 ≤ log (1 + A) + ν := by
    have hla : 0 ≤ log (1 + A) := log_nonneg (by linarith)
    linarith
  calc
    p * log (1 + M) ≤ p * (log (1 + A) + ν) :=
      mul_le_mul_of_nonneg_left hlog hp
    _ ≤ (C / ν ^ 2) * (log (1 + A) + ν) :=
      mul_le_mul_of_nonneg_right hpC hright
    _ = C * log (1 + A) / ν ^ 2 + C / ν := by
      field_simp [hν0.ne']
      <;> ring

/-- Paper: prop:positive (Proposition F.32), the explicit rare correction rate.
-/
theorem flatExceptionRates {τ : Type*} {l : Filter τ}
    (ν p M : τ → ℝ) (A C : ℝ) (hA : 0 ≤ A)
    (hν : Tendsto ν l atTop)
    (hp0 : ∀ᶠ t in l, 0 ≤ p t)
    (hM0 : ∀ᶠ t in l, 0 ≤ M t)
    (hpC : ∀ᶠ t in l, p t ≤ C / (ν t) ^ 2)
    (hMA : ∀ᶠ t in l, M t ≤ A * exp (ν t)) :
    Tendsto p l (𝓝 0) ∧
      Tendsto (fun t => p t * log (1 + M t)) l (𝓝 0) := by
  have hinv : Tendsto (fun t => (ν t)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hν
  have hc : Tendsto (fun t => C / (ν t) ^ 2) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hinv.pow 2).const_mul C
  have hlarge : ∀ᶠ t in l, 1 ≤ ν t := hν.eventually_ge_atTop 1
  have hlograte : Tendsto
      (fun t => C * log (1 + A) / (ν t) ^ 2 + C / ν t) l (𝓝 0) := by
    have hleft := (hinv.pow 2).const_mul (C * log (1 + A))
    have hright := hinv.const_mul C
    simpa only [div_eq_mul_inv, inv_pow,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using hleft.add hright
  constructor
  · exact squeeze_zero' hp0 hpC hc
  · apply squeeze_zero' _ _ hlograte
    · filter_upwards [hp0, hM0] with t hpt hMt
      exact mul_nonneg hpt (log_nonneg (by linarith))
    · filter_upwards [hp0, hM0, hpC, hMA, hlarge] with t hpt hMt hpCt hMAt hνt
      exact flatLogMomentBound hpt hMt hA hνt hpCt hMAt

/-- Paper: prop:positive (Proposition F.32), the explicit rare correction rate.
-/
theorem correctionEntropyTendstoFromRates {τ : Type*} {l : Filter τ}
    (ν p q M : τ → ℝ) (A C : ℝ) (hA : 0 ≤ A)
    (hν : Tendsto ν l atTop) (hq : Tendsto q l (𝓝 0))
    (hp0 : ∀ᶠ t in l, 0 ≤ p t)
    (hM0 : ∀ᶠ t in l, 0 ≤ M t)
    (hpC : ∀ᶠ t in l, p t ≤ C / (ν t) ^ 2)
    (hMA : ∀ᶠ t in l, M t ≤ A * exp (ν t)) :
    Tendsto (fun t => correctionEntropyBound (p t) (q t) (M t)) l (𝓝 0) := by
  obtain ⟨hp, hlog⟩ := flatExceptionRates ν p M A C hA hν hp0 hM0 hpC hMA
  have hp1 : ∀ᶠ t in l, p t ≤ 1 := by
    filter_upwards [hp.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with t ht
    exact ht.le
  exact correctionEntropyBoundTendsto p q M hp0 hp1 hM0 hp hq hlog

#print axioms logOneAddBoundFromExp
#print axioms flatLogMomentBound
#print axioms flatExceptionRates
#print axioms correctionEntropyTendstoFromRates

end LambertDigits.Profiles.Adaptive.PositiveEntropy
