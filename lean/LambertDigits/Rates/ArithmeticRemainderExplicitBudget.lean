import LambertDigits.Rates.ArithmeticRemainderExplicitMoments
import LambertDigits.Rates.ArithmeticRemainderBudget

/-! (Q2), with the fixed constant 104 and entirely explicit finite checks. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

theorem optimized_ambient_capacity_bound_at {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B) (Y : ℕ)
    (hL : 2≤ell d Y) (hJ : ((J d B Y+1:ℕ):ℝ)≤(3/2:ℝ)*(ell d Y:ℝ)) :
    0<C.capacity B Y ∧
      (((C.D Y*(C.J Y+1)+1:ℕ):ℝ)/C.capacity B Y)≤4/log (B:ℝ) := by
  have hL' : 2≤C.L Y := by simpa only [h.L_eq] using hL
  have hD' : 1≤C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hcap := C.capacity_pos hB (by omega) hD'
  refine ⟨hcap,?_⟩
  have hJ' : ((C.J Y+1:ℕ):ℝ)≤(3/2:ℝ)*(C.L Y:ℝ) := by simpa only [h.J_eq,h.L_eq] using hJ
  have hDreal : (1:ℝ)≤C.D Y := by exact_mod_cast hD'
  have hLreal : (2:ℝ)≤C.L Y := by exact_mod_cast hL'
  have hc : C.D Y≤2*(Ioc (C.D Y/2) (C.D Y)).card := by rw [Nat.card_Ioc]; omega
  have hc' : (C.D Y:ℝ)≤2*((Ioc (C.D Y/2) (C.D Y)).card:ℝ) := by exact_mod_cast hc
  have hnum : ((C.D Y*(C.J Y+1)+1:ℕ):ℝ)≤
      4*((Ioc (C.D Y/2) (C.D Y)).card:ℝ)*(C.L Y:ℝ) := by
    have hjmul := mul_le_mul_of_nonneg_left hJ' (Nat.cast_nonneg (C.D Y): (0:ℝ)≤C.D Y)
    have hcmul := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (C.L Y): (0:ℝ)≤C.L Y)
    have hdl := mul_le_mul hDreal hLreal (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤C.D Y)
    push_cast at hjmul ⊢
    nlinarith
  apply (div_le_iff₀ hcap).mpr
  have hl : log (B:ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<B by omega))).ne'
  exact hnum.trans_eq (by unfold ModelData.capacity; field_simp [hl])

/-- Actual finite common-remainder entropy, under the displayed AP and read bounds. -/
theorem optimized_paperRest_budget_applies_at {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y : ℕ) (hAP : 2*Q d Y≤N d Y) (hSY : ∀ p∈d.S₀,p≤D d Y)
    (hT : T d B Y≤N d Y) (hL : 2≤ell d Y)
    (hJ : ((J d B Y+1:ℕ):ℝ)≤(3/2:ℝ)*(ell d Y:ℝ)) :
    0≤(C.withPaperRemainder pivot).remainderCost B Y ∧
      (C.withPaperRemainder pivot).remainderCost B Y≤
        C.paperRestFiniteBudget Y (3*C.scale Y)/C.capacity B Y := by
  have hcap := optimized_ambient_capacity_bound_at C h hB Y hL hJ
  have hSY : ∀ p ∈ d.S₀, p ≤ C.D Y := by simpa only [h.D_eq] using hSY
  have hT : C.D Y*(C.J Y+1)≤C.scale Y := by
    simpa only [h.D_eq,h.J_eq,scale_eq_optimized C h,T] using hT
  have hQ : 0 < C.Q Y := by rw [h.Q_eq]; exact Q_pos d Y
  have hN : 2*C.Q Y ≤ C.scale Y := by
    simpa only [h.Q_eq, scale_eq_optimized C h] using hAP
  have hD : 0 < C.D Y := by rw [h.D_eq]; exact D_pos d Y
  have hmod : ∀ p ∈ (C.Q Y).factorization.support, p ≤ C.D Y := by
    simp only [h.Q_eq, h.D_eq]
    intro p hp
    rw [Nat.support_factorization] at hp
    exact dilationCRTModulus_prime_support (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hread : ∀ r ∈ Ioc (C.D Y/2) (C.D Y), r ∣ C.Q Y := by
    intro r hr
    rw [h.D_eq] at hr
    rw [h.Q_eq]
    exact dvd_dilationCRTModulus (by have := (mem_Ioc.mp hr).1; omega) (mem_Ioc.mp hr).2
  have hcut : ∀ p ∈ smallPrimeWindow (C.D Y), C.D Y ≤ p^(C.Q Y).factorization p := by
    intro p hp
    rw [h.D_eq] at hp
    rw [h.D_eq, h.Q_eq]
    exact (dilationCRTModulus_small_prime_power (mem_smallPrimeWindow.mp hp).1
      (mem_smallPrimeWindow.mp hp).2).le
  have hX : ∀ s ∈ range (C.Q Y), ∀ t ∈ range (C.D Y*(C.J Y+1)+1),
      ∀ n ∈ apClass (C.scale Y) (C.Q Y) s, n+t ≤ 3*C.scale Y := by
    intro s hs t ht n hn
    have ht' : t ≤ C.D Y*(C.J Y+1) := by have := mem_range.mp ht; omega
    have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).2
    omega
  constructor
  · change 0 ≤ (((∑ s ∈ range (C.Q Y), apEntropy
        ((C.withPaperRemainder pivot).remainder Y s) (C.scale Y) (C.Q Y) s) / C.Q Y) / C.capacity B Y)
    apply div_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) hcap.1.le
    apply sum_nonneg
    intro s hs
    rw [← apSample_H _ s hQ hN]
    exact Sample.H_nonneg _ _
  · exact C.withPaperRemainder_remainderCost_le pivot B Y (3*C.scale Y)
      hQ hN hD hmod hSY hread hcut hX hcap.1.le

/-- (Q2), literally in bits per retained symbol, with
`CV = 104` and only explicitly stated finite numerical conditions. -/
theorem optimized_remainder_bits_budget_at {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y)
    (Y : ℕ) (hlambda : 4096≤lambda d Y) (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1)
    (hAP : 2*Q d Y≤N d Y) (hSY : ∀ p∈d.S₀,p≤D d Y)
    (hT : T d B Y≤N d Y) (hL : 2≤ell d Y)
    (hJ : ((J d B Y+1:ℕ):ℝ)≤(3/2:ℝ)*(ell d Y:ℝ)) :
    logb 2 (B:ℝ)*(C.withPaperRemainder pivot).remainderCost B Y≤
      4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+104)/log 2+4)+
        20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  have hfinite := optimized_paperRest_budget_applies_at C h hB pivot Y hAP hSY hT hL hJ
  have hcapacity := optimized_ambient_capacity_bound_at C h hB Y hL hJ
  have hlarge := largeRecordEntropy_le_explicit_at d Y hlambda hD hDlog hb
  have hN : 1≤N d Y := by have := Q_pos d Y; omega
  have hsmall := smallResidualEntropy_le_three_at d Y hN hb
  have hnu : 0≤nu d Y := log_nonneg (by linarith : 1≤lambda d Y)
  let A : ℝ := logb 2 (B:ℝ)*(((C.D Y*(C.J Y+1)+1:ℕ):ℝ)/C.capacity B Y)
  let rho : ℝ := LambertDigits.Arithmetic.Model.divisorDensity (D d Y)
  let piRatio : ℝ := ((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ)
  let V := largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y)
  let E := natMeanEntropyBound (smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y))
  let ellV := log (5*nu d Y+104)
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
theorem selectedData_remainder_bits_budget_at (d : MStarDataDiv a) {B : ℕ}
    (hB : 2≤B) (theta : ℕ→ℝ) (angle : ℝ) (vbar : ℕ→ℤ)
    (bottom gap : ℕ→ℕ) (reserve : ℕ→ℝ)
    (Y : ℕ) (hlambda : 4096≤lambda d Y) (hD : 72≤D d Y)
    (hDlog : 4*log (8*d.majorantBase^2:ℕ)≤(D d Y:ℝ))
    (hb : (D d Y:ℝ)*repeatedBoundary d Y≤1)
    (hAP : 2*Q d Y≤N d Y) (hSY : ∀ p∈d.S₀,p≤D d Y)
    (hT : T d B Y≤N d Y) (hL : 2≤ell d Y)
    (hJ : ((J d B Y+1:ℕ):ℝ)≤(3/2:ℝ)*(ell d Y:ℝ)) :
    logb 2 (B:ℝ)*(selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y≤
      4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+104)/log 2+4)+
        20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  change logb 2 (B:ℝ)*(neutralData d B theta).remainderCost B Y≤_
  unfold neutralData
  exact optimized_remainder_bits_budget_at _ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ hB _ Y
    hlambda hD hDlog hb hAP hSY hT hL hJ

end
end LambertDigits.Rates.Arithmetic
