import LambertDigits.Profiles.Adaptive.CenteredProfileReadback
import LambertDigits.Profiles.Adaptive.ShiftedScales

/-! # The real arithmetic band lies in the true centered profile envelope -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem shiftedBandDivCenterTendsto {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (t : ℝ) :
    Tendsto (fun i => shiftedLambda (v i) t ^ (2 / 3 : ℝ) / (v i : ℝ)) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (shiftedLambdaTendsto hv t)
  have h := hp.mul (shiftedLambdaDivCenterTendsto hv t)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [(shiftedLambdaTendsto hv t).eventually_gt_atTop 0] with i hi
  have hpow : shiftedLambda (v i) t ^ (-(1 / 3 : ℝ)) * shiftedLambda (v i) t =
      shiftedLambda (v i) t ^ (2 / 3 : ℝ) := by
    calc
      _ = shiftedLambda (v i) t ^ (-(1 / 3 : ℝ)) * shiftedLambda (v i) t ^ (1 : ℝ) := by
        rw [rpow_one]
      _ = _ := by rw [← rpow_add hi]; congr 1; norm_num
  dsimp only [Function.comp_def]
  rw [← mul_div_assoc, hpow]

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The literal wider arithmetic band is eventually central for h=v.
-/
theorem shiftedBandCentralEventually {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) (t : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∀ k : ℕ,
      |(k : ℝ) - shiftedLambda (v i) t| ≤ shiftedLambda (v i) t ^ (2 / 3 : ℝ) / 4 →
        |(k : ℝ) - (v i : ℝ)| ≤ (v i : ℝ) / 4 := by
  have h := ((shiftedBandDivCenterTendsto hv t).div_const 4).add
    ((sqrtDivCenterTendsto hv).const_mul |t|)
  simp only [zero_div, mul_zero, add_zero] at h
  have hb := h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hb, hv.eventually_ge_atTop 1] with i hi hvpos k hk
  have hvR : (0 : ℝ) < v i := by exact_mod_cast (show 0 < v i by omega)
  have hdiv : (shiftedLambda (v i) t ^ (2 / 3 : ℝ) / 4 + |t| * sqrt (v i : ℝ)) /
      (v i : ℝ) ≤ 1 / 4 := by convert! hi using 1 <;> ring
  have hbound := (div_le_iff₀ hvR).mp hdiv
  have hshift : |shiftedLambda (v i) t - (v i : ℝ)| = |t| * sqrt (v i : ℝ) := by
    simp only [shiftedLambda, add_sub_cancel_left, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have htriangle := abs_sub_le (k : ℝ) (shiftedLambda (v i) t) (v i : ℝ)
  rw [hshift] at htriangle
  linarith

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The exponential profile envelope read at every actual natural counter value.
-/
theorem ProfileClass.centeredValueExponentialBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (C : ℝ) (hC : 0 ≤ C) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ v : ℕ in atTop, ∀ k : ℕ,
      s v * sqrt (v : ℝ) ≤ C → |(k : ℝ) - (v : ℝ)| ≤ (v : ℝ) / 4 →
      |(ψ k : ℝ) - (ψ v : ℝ)| ≤
        C₁ * exp ((log (windowGrowthBase c Γ) / sqrt (v : ℝ)) * |(k : ℝ) - (v : ℝ)|) := by
  obtain ⟨C₁, hC₁, hbound⟩ := hK.centeredExponentialEnvelope C hC
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with v hbound hv k hspread hk
  have hvpos : 0 < v := by omega
  have hsqrt : 0 < sqrt (v : ℝ) := sqrt_pos.2 (by exact_mod_cast hvpos)
  have hx : |((k : ℝ) - (v : ℝ)) / sqrt (v : ℝ)| ≤ sqrt (v : ℝ) / 4 := by
    rw [abs_div, abs_of_pos hsqrt]
    apply (div_le_iff₀ hsqrt).mpr
    nlinarith [sq_sqrt (Nat.cast_nonneg v)]
  have hmain := hbound (((k : ℝ) - (v : ℝ)) / sqrt (v : ℝ)) hspread hx
  rw [centeredProfileIndexAtCounter v k hvpos] at hmain
  change |(ψ k : ℝ) - (ψ v : ℝ)| ≤ _ at hmain
  have hM : 0 < windowGrowthBase c Γ := zero_lt_one.trans hK.windowGrowthBaseGtOne
  convert! hmain using 1
  rw [rpow_def_of_pos hM, abs_div, abs_of_pos hsqrt]
  congr 2
  ring

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.shiftedBandDivCenterTendsto
#print axioms LambertDigits.Profiles.Adaptive.shiftedBandCentralEventually
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredValueExponentialBoundEventually
