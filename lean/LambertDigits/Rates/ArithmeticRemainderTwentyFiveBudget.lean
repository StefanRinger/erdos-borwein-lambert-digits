import LambertDigits.Rates.ArithmeticRemainderExplicitBudget
import LambertDigits.Rates.ArithmeticRemainderTwentyFiveMoments

/-! (Q2): the genuine finite bit budget with constant 25. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- (Q2), literally in bits per retained symbol, with
`CV = 25` and only explicitly stated finite numerical conditions. -/
theorem optimized_remainder_bits_twentyfive_at {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y : ℕ) (hlambda : 4096≤lambda d Y) (hnu : 198≤nu d Y) (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1)
    (hAP : 2*Q d Y≤N d Y) (hSY : ∀ p∈d.S₀,p≤D d Y)
    (hT : T d B Y≤N d Y) (hL : 2≤ell d Y)
    (hJ : ((J d B Y+1:ℕ):ℝ)≤(3/2:ℝ)*(ell d Y:ℝ)) :
    logb 2 (B:ℝ)*(C.withPaperRemainder pivot).remainderCost B Y≤
      4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+25)/log 2+4)+
        20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  have hfinite := optimized_paperRest_budget_applies_at C h hB pivot Y hAP hSY hT hL hJ
  have hcapacity := optimized_ambient_capacity_bound_at C h hB Y hL hJ
  have hlarge := largeRecordEntropy_le_twentyfive_at d Y hlambda hnu hD hDlog hb
  have hN : 1≤N d Y := by have := Q_pos d Y; omega
  have hsmall := smallResidualEntropy_le_three_at d Y hN hb
  have hnu : 0≤nu d Y := log_nonneg (by linarith : 1≤lambda d Y)
  let A : ℝ := logb 2 (B:ℝ)*(((C.D Y*(C.J Y+1)+1:ℕ):ℝ)/C.capacity B Y)
  let rho : ℝ := LambertDigits.Arithmetic.Model.divisorDensity (D d Y)
  let piRatio : ℝ := ((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ)
  let V := largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y)
  let E := natMeanEntropyBound (smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y))
  let ellV := log (5*nu d Y+25)
  have hfactor0 : 0≤logb 2 (B:ℝ) := by
    unfold logb
    exact div_nonneg (log_nonneg (by exact_mod_cast (show 1≤B by omega)))
      (log_nonneg (by norm_num))
  have hA0 : 0≤A := mul_nonneg hfactor0 (div_nonneg (Nat.cast_nonneg _) hcapacity.1.le)
  have hr0 : 0≤rho := LambertDigits.Arithmetic.Model.divisor_density_nonneg _
  have hp0 : 0≤piRatio := by unfold piRatio; positivity
  have hlog0 : 0≤ellV := log_nonneg (by linarith)
  have hterms : rho*V+piRatio*E ≤ rho*(ellV+2)+piRatio*3 :=
    add_le_add (mul_le_mul_of_nonneg_left hlarge hr0) (mul_le_mul_of_nonneg_left hsmall hp0)
  have htarget0 : 0≤rho*(ellV+2)+piRatio*3 := by positivity
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hlogB : log (2:ℝ)≤log (B:ℝ) := log_le_log (by norm_num) (by exact_mod_cast hB)
  have hA : A≤4/log (2:ℝ) := by
    have hb := mul_le_mul_of_nonneg_left hcapacity.2 hfactor0
    change A≤logb 2 (B:ℝ)*(4/log (B:ℝ)) at hb
    apply hb.trans_eq
    have hlogB0 : log (B:ℝ)≠0 := (hlog2.trans_le hlogB).ne'
    unfold logb
    field_simp [hlogB0]

  have heq : logb 2 (B:ℝ)*(C.paperRestFiniteBudget Y (3*C.scale Y)/C.capacity B Y) = A*(rho*V+piRatio*E) := by
    simp only [ModelData.paperRestFiniteBudget,scale_eq_optimized C h,h.D_eq,h.Q_eq,h.w_eq,h.z_eq,
      A,rho,V,E,piRatio,Q,LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.octaveDensity_eq_divisorDensity]
    ring
  have hfinite' := mul_le_mul_of_nonneg_left hfinite.2 hfactor0
  rw [heq] at hfinite'
  calc
    logb 2 (B:ℝ)*(C.withPaperRemainder pivot).remainderCost B Y ≤ A*(rho*V+piRatio*E) := hfinite'
    _ ≤ A*(rho*(ellV+2)+piRatio*3) := mul_le_mul_of_nonneg_left hterms hA0
    _ ≤ (4/log 2)*(rho*(ellV+2)+piRatio*3) := mul_le_mul_of_nonneg_right hA htarget0
    _ ≤ _ := by
      have halgebra : (4/log 2)*(rho*(ellV+2)+piRatio*3)≤4*rho*(ellV/log 2+4)+20*piRatio := by
        have hfour : 8/log (2:ℝ)≤16 := (div_le_iff₀ hlog2).mpr (by linarith [LambertDigits.Rates.erdos_log_two_lower])
        have hcap : 12/log (2:ℝ)≤20 := (div_le_iff₀ hlog2).mpr (by linarith [LambertDigits.Rates.erdos_log_two_lower])
        have hr := mul_le_mul_of_nonneg_left hfour hr0
        have hp := mul_le_mul_of_nonneg_left hcap hp0
        ring_nf at hr hp ⊢
        linarith only [hr,hp]
      convert halgebra using 1 <;> dsimp only [rho,ellV,piRatio] <;> ring

/-- The actual selected source satisfies the explicit finite bit budget. -/
theorem selectedData_remainder_bits_twentyfive_at (d : MStarDataDiv a) {B : ℕ}
    (hB : 2≤B) (theta : ℕ→ℝ) (angle : ℝ) (vbar : ℕ→ℤ)
    (bottom gap : ℕ→ℕ) (reserve : ℕ→ℝ)
    (Y : ℕ) (hlambda : 4096≤lambda d Y) (hnu : 198≤nu d Y) (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1)
    (hAP : 2*Q d Y≤N d Y) (hSY : ∀ p∈d.S₀,p≤D d Y)
    (hT : T d B Y≤N d Y) (hL : 2≤ell d Y)
    (hJ : ((J d B Y+1:ℕ):ℝ)≤(3/2:ℝ)*(ell d Y:ℝ)) :
    logb 2 (B:ℝ)*(selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y≤
      4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+25)/log 2+4)+
        20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  change logb 2 (B:ℝ)*(neutralData d B theta).remainderCost B Y≤_
  unfold neutralData
  exact optimized_remainder_bits_twentyfive_at _ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ hB _ Y
    hlambda hnu hD hDlog hb hAP hSY hT hL hJ

end
end LambertDigits.Rates.Arithmetic
