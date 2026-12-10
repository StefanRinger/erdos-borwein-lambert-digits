import LambertDigits.Rates.ArithmeticRemainderMoments
import LambertDigits.Rates.ArithmeticRemainderCapacity
import LambertDigits.Normality.Divergence.Exponential.RemainderEntropy
import LambertDigits.Rates.Erdos

/-! The quantitative remainder budget of the actual optimized finite protocol. -/
namespace LambertDigits.Rates.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential APMoments
open scoped Classical Topology
noncomputable section
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

theorem optimized_paperRest_budget_applies_eventually {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2 ≤ B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ∀ᶠ Y in atTop, 0 ≤ (C.withPaperRemainder pivot).remainderCost B Y ∧
      (C.withPaperRemainder pivot).remainderCost B Y ≤
        C.paperRestFiniteBudget Y (3*C.scale Y) / C.capacity B Y := by
  filter_upwards [two_Q_le_N_eventually d,
    exceptional_primes_small_eventually d,
    T_le_N_eventually d hB,
    optimized_ambient_capacity_bound_eventually C h hB] with Y hAP hSY hT hcap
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

/-- A normalized-deficit consequence of condition Q2.
The literal bit-entropy statement is `optimized_remainder_bits_budget_eventually`. -/
theorem optimized_remainder_budget_eventually {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ∃ CV : ℝ, 0≤CV ∧ ∀ᶠ Y in atTop,
      (C.withPaperRemainder pivot).remainderCost B Y ≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4) +
          20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  obtain ⟨CV,hCV,hlarge⟩ := largeRecordEntropy_sharp_eventually d
  refine ⟨CV,hCV,?_⟩
  filter_upwards [optimized_paperRest_budget_applies_eventually C h hB pivot,
    optimized_ambient_capacity_bound_eventually C h hB,hlarge,
    smallResidualEntropy_le_three_eventually d,
    (nu_tendsto d).eventually_ge_atTop 1] with Y hfinite hcapacity hlarge hsmall hnu
  let A : ℝ := ((C.D Y*(C.J Y+1)+1:ℕ):ℝ)/C.capacity B Y
  let rho : ℝ := LambertDigits.Arithmetic.Model.divisorDensity (D d Y)
  let piRatio : ℝ := ((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ)
  let V := largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y)
  let E := natMeanEntropyBound (smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y))
  let ellV := log (5*nu d Y+CV)
  have hA0 : 0≤A := div_nonneg (Nat.cast_nonneg _) hcapacity.1.le
  have hr0 : 0≤rho := LambertDigits.Arithmetic.Model.divisor_density_nonneg _
  have hp0 : 0≤piRatio := by unfold piRatio; positivity
  have hlog0 : 0≤ellV := log_nonneg (by linarith)
  have hterms : rho*V+piRatio*E ≤ rho*(ellV+2)+piRatio*3 :=
    add_le_add (mul_le_mul_of_nonneg_left hlarge hr0) (mul_le_mul_of_nonneg_left hsmall hp0)
  have htarget0 : 0≤rho*(ellV+2)+piRatio*3 := by positivity
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hlogB : log (2:ℝ)≤log (B:ℝ) := log_le_log (by norm_num) (by exact_mod_cast hB)
  have hA : A≤4/log (2:ℝ) := hcapacity.2.trans (div_le_div_of_nonneg_left (by norm_num) hlog2 hlogB)
  have heq : C.paperRestFiniteBudget Y (3*C.scale Y)/C.capacity B Y = A*(rho*V+piRatio*E) := by
    simp only [ModelData.paperRestFiniteBudget,scale_eq_optimized C h,h.D_eq,h.Q_eq,h.w_eq,h.z_eq,
      A,rho,V,E,piRatio,Q,LambertDigits.Resonance.Geometry.Converse.ExponentialParameters.octaveDensity_eq_divisorDensity]
    ring
  have hfinite' := hfinite.2
  rw [heq] at hfinite'
  calc
    (C.withPaperRemainder pivot).remainderCost B Y ≤ A*(rho*V+piRatio*E) := hfinite'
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

/-- The neutral source retains the same literal optimized remainder budget. -/
theorem neutralData_remainder_budget_eventually (d : MStarDataDiv a) {B : ℕ}
    (hB : 2≤B) (theta : ℕ→ℝ) :
    ∃ CV : ℝ, 0≤CV ∧ ∀ᶠ Y in atTop,
      (neutralData d B theta).remainderCost B Y ≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4) +
          20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  unfold neutralData
  exact optimized_remainder_budget_eventually _ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ hB _

/-- (Q2), for the actual selected source; pivot selection
changes no record, residue law, or joint word capacity. -/
theorem selectedData_remainder_budget_eventually (d : MStarDataDiv a) {B : ℕ}
    (hB : 2≤B) (theta : ℕ→ℝ) (angle : ℝ) (vbar : ℕ→ℤ)
    (bottom gap : ℕ→ℕ) (reserve : ℕ→ℝ) :
    ∃ CV : ℝ, 0≤CV ∧ ∀ᶠ Y in atTop,
      (selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4) +
          20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  exact neutralData_remainder_budget_eventually d hB theta

/-- (Q2), literally in bits per retained symbol. -/
theorem optimized_remainder_bits_budget_eventually {B : ℕ}
    (h : HasOptimizedParameters C B) (hB : 2≤B)
    (pivot : ∀ Y s, C.PaperProtocolValue Y s → C.Source Y → C.PivotRecord Y) :
    ∃ CV : ℝ, 0≤CV ∧ ∀ᶠ Y in atTop,
      logb 2 (B:ℝ)*(C.withPaperRemainder pivot).remainderCost B Y ≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4) +
          20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  obtain ⟨CV,hCV,hlarge⟩ := largeRecordEntropy_sharp_eventually d
  refine ⟨CV,hCV,?_⟩
  filter_upwards [optimized_paperRest_budget_applies_eventually C h hB pivot,
    optimized_ambient_capacity_bound_eventually C h hB,hlarge,
    smallResidualEntropy_le_three_eventually d,
    (nu_tendsto d).eventually_ge_atTop 1] with Y hfinite hcapacity hlarge hsmall hnu
  let A : ℝ := logb 2 (B:ℝ)*(((C.D Y*(C.J Y+1)+1:ℕ):ℝ)/C.capacity B Y)
  let rho : ℝ := LambertDigits.Arithmetic.Model.divisorDensity (D d Y)
  let piRatio : ℝ := ((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ)
  let V := largeRecordEntropyBudget d (N d Y) (Q d Y) (D d Y) (3*N d Y) (w d Y) (z d Y)
  let E := natMeanEntropyBound (smallResidualMomentBound (N d Y) (Q d Y) (3*N d Y))
  let ellV := log (5*nu d Y+CV)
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

/-- The neutral actual source, in bits per retained symbol. -/
theorem neutralData_remainder_bits_budget_eventually (d : MStarDataDiv a) {B : ℕ}
    (hB : 2≤B) (theta : ℕ→ℝ) :
    ∃ CV : ℝ, 0≤CV ∧ ∀ᶠ Y in atTop,
      logb 2 (B:ℝ)*(neutralData d B theta).remainderCost B Y ≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4) +
          20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  unfold neutralData
  exact optimized_remainder_bits_budget_eventually _ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ hB _

/-- (Q2), for the actual selected source; pivot selection
changes no record, residue law, or joint word capacity. -/
theorem selectedData_remainder_bits_budget_eventually (d : MStarDataDiv a) {B : ℕ}
    (hB : 2≤B) (theta : ℕ→ℝ) (angle : ℝ) (vbar : ℕ→ℤ)
    (bottom gap : ℕ→ℕ) (reserve : ℕ→ℝ) :
    ∃ CV : ℝ, 0≤CV ∧ ∀ᶠ Y in atTop,
      logb 2 (B:ℝ)*(selectedData d B theta angle vbar bottom gap reserve).remainderCost B Y ≤
        4*LambertDigits.Arithmetic.Model.divisorDensity (D d Y)*(log (5*nu d Y+CV)/log 2+4) +
          20*((smallPrimeWindow (D d Y)).card:ℝ)/(D d Y:ℝ) := by
  exact neutralData_remainder_bits_budget_eventually d hB theta

end
end LambertDigits.Rates.Arithmetic
