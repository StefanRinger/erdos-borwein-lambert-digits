import LambertDigits.Profiles.Adaptive.PositiveCorrectionRates

/-! # A single entropy threshold for all varying source coordinates

The source alphabets and the number of coordinates may change with the
scale. The conclusion is uniform over all probabilities satisfying the
proved rare-event bounds, rather than only pointwise in a fixed index.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.PositiveEntropy

/-- Paper: prop:positive (Proposition F.32), uniform vanishing of
the true correction entropy cost, including p=0 and arbitrary dependence.
-/
theorem correctionEntropyUniformlySmall {τ : Type*} {l : Filter τ}
    (ν qBound : τ → ℝ) (A C : ℝ) (hA : 0 ≤ A)
    (hν : Tendsto ν l atTop) (hq : Tendsto qBound l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ p q M : ℝ,
      0 ≤ p → p ≤ C/(ν t)^2 → 0 ≤ q → q ≤ qBound t →
      0 ≤ M → M ≤ A*exp (ν t) → correctionEntropyBound p q M < ε := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have heps : 0 < ε*log 2/8 := by positivity
  obtain ⟨δb,hδb,hbinary⟩ := Metric.continuousAt_iff.mp
    binEntropy_continuous.continuousAt (ε*log 2/8) heps
  obtain ⟨δl,hδl,hplog⟩ := Metric.continuousAt_iff.mp
    continuous_mul_log.continuousAt (ε*log 2/8) heps
  have hinv : Tendsto (fun t => (ν t)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hν
  have hP : Tendsto (fun t => C/(ν t)^2) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
      using (hinv.pow 2).const_mul C
  have hL : Tendsto (fun t => C*log (1+A)/(ν t)^2+C/ν t) l (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero]
      using ((hinv.pow 2).const_mul (C*log (1+A))).add (hinv.const_mul C)
  filter_upwards [hP.eventually (gt_mem_nhds hδb),hP.eventually (gt_mem_nhds hδl),
    hP.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hP.eventually (gt_mem_nhds (by positivity : 0 < ε/24)),
    hq.eventually (gt_mem_nhds hδb),hL.eventually (gt_mem_nhds heps),
    hν.eventually_ge_atTop 1]
      with t hPb hPl hPone hPe hQb hLe hνt
  intro p q M hp hpP hq0 hqQ hM hMA
  have hpδb : dist p 0 < δb := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hp] using hpP.trans_lt hPb
  have hqδb : dist q 0 < δb := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hq0] using hqQ.trans_lt hQb
  have hpδl : dist p 0 < δl := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hp] using hpP.trans_lt hPl
  have hbp : |binEntropy p| < ε*log 2/8 := by
    simpa only [Real.dist_eq,binEntropy_zero,sub_zero] using hbinary hpδb
  have hbq : |binEntropy q| < ε*log 2/8 := by
    simpa only [Real.dist_eq,binEntropy_zero,sub_zero] using hbinary hqδb
  have hpl : |p*log p| < ε*log 2/8 := by
    simpa only [Real.dist_eq,zero_mul,sub_zero] using hplog hpδl
  have hp1 : p ≤ 1 := (hpP.trans_lt hPone).le
  have hrare := rareLogMomentBound hp hp1 hM
  have hflat := flatLogMomentBound hp hM hA hνt hpP hMA
  have hrareSmall : p*log (1+M/p) < ε*log 2/4 := by
    linarith [(abs_lt.mp hpl).1]
  have hbpDiv : binEntropy p/log 2 < ε/8 := by
    apply (div_lt_iff₀ hlog2).mpr
    linarith [(abs_lt.mp hbp).2]
  have hbqDiv : binEntropy q/log 2 < ε/8 := by
    apply (div_lt_iff₀ hlog2).mpr
    linarith [(abs_lt.mp hbq).2]
  have hrareDiv : 2*(p*log (1+M/p))/log 2 < ε/2 := by
    apply (div_lt_iff₀ hlog2).mpr
    linarith
  have hsmallP : 6*p < ε/4 := by linarith [hpP.trans_lt hPe]
  have heq : correctionEntropyBound p q M =
      binEntropy q/log 2+binEntropy p/log 2+2*(p*log (1+M/p))/log 2+6*p := by
    unfold correctionEntropyBound logb
    ring
  rw [heq]
  linarith

end LambertDigits.Profiles.Adaptive.PositiveEntropy

#print axioms LambertDigits.Profiles.Adaptive.PositiveEntropy.correctionEntropyUniformlySmall
