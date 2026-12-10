import LambertDigits.Foundations.Analytic.RealPrimeTailBudget

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Resonance.Geometry.Parameter

/-- Paper: zero:onepoint, the literal real Rankin tilt.
-/
def realZeroRankinTilt (L : ℕ) (N : ℝ) : ℝ := 2 / Real.log (realZeroUpperCutoff L N)

/-- Paper: zero:onepoint, the real-dependent upper prime endpoint tends to infinity.
-/
theorem realZeroPrimeCutoffTendsto {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (realZeroPrimeCutoff L) atTop atTop := by
  have hu : (0 : ℝ) < level L := by unfold level order; positivity
  exact tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (one_div_pos.mpr hu))

/-- Paper: zero:onepoint, unchanged real Rankin window.
-/
theorem realZeroUpperLogPositive {L : ℕ} {N : ℝ} (hL : 1 ≤ L) (hN : 2 ≤ N) :
    0 < Real.log (realZeroUpperCutoff L N) := by
  have hNr : (1 : ℝ) < N := by linarith
  have hLp : 0 < L := by omega
  have hu : (0 : ℝ) < level L := by unfold level order; positivity
  unfold realZeroUpperCutoff
  rw [Real.log_rpow (by linarith : (0 : ℝ) < N)]
  exact mul_pos (one_div_pos.mpr hu) (Real.log_pos hNr)

/-- Paper: zero:onepoint, unchanged real Rankin window.
-/
theorem realZeroRankinTiltNonnegative {L : ℕ} {N : ℝ} (hL : 1 ≤ L) (hN : 2 ≤ N) :
    0 ≤ realZeroRankinTilt L N := by
  unfold realZeroRankinTilt
  exact div_nonneg (by norm_num) (realZeroUpperLogPositive hL hN).le

/-- Paper: zero:onepoint, unchanged real Rankin window.
-/
theorem realZeroRankinSubtraction {L : ℕ} {N : ℝ} (hL : 1 ≤ L) (hN : 2 ≤ N) :
    realZeroRankinTilt L N * Real.log ((N : ℝ) ^ theta L) = (order L : ℝ) / 2 := by
  have hNr : (1 : ℝ) < N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hlN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hNr).ne'
  have hk : (order L : ℝ) ≠ 0 := by unfold order; positivity
  unfold realZeroRankinTilt realZeroUpperCutoff theta
  rw [Real.log_rpow hNp, Real.log_rpow hNp]
  simp only [level, Nat.cast_pow]
  field_simp
  <;> ring

/-- Paper: zero:onepoint, unchanged real Rankin window.
-/
theorem realZeroRankinPrimeSum {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Finset ℕ, P ⊆ (realZeroPrimeCutoff L N).primesLE →
      (∑ p ∈ P, ((p : ℝ) ^ (realZeroRankinTilt L N - 1) - (p : ℝ)⁻¹)) ≤ 14 := by
  have hA : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hA14 : Real.exp 2 - 1 < (14 : ℝ) := by
    have he : Real.exp 2 = Real.exp 1 ^ 2 := by simpa using Real.exp_nat_mul (1 : ℝ) 2
    rw [he]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hfullNat := LambertDigits.Digits.Foundation.Resonant.prime_tilt_sum_eventually_le
    (fun _ : ℕ => 0) (fun z : ℕ => z) tendsto_id hA hA14
  have hfull := (realZeroPrimeCutoffTendsto hL).eventually hfullNat
  filter_upwards [hfull, (realZeroPrimeCutoffTendsto hL).eventually_ge_atTop 2,
    eventually_ge_atTop 2] with N hfullN hzN hN
  intro P hP
  have hzr : (1 : ℝ) < realZeroPrimeCutoff L N := by exact_mod_cast (show 1 < realZeroPrimeCutoff L N by omega)
  have hlogz : 0 < Real.log (realZeroPrimeCutoff L N : ℝ) := Real.log_pos hzr
  have hzle : (realZeroPrimeCutoff L N : ℝ) ≤ realZeroUpperCutoff L N :=
    Nat.floor_le (Real.rpow_nonneg ((by linarith : (0 : ℝ) ≤ N)) _)
  have hlogle : Real.log (realZeroPrimeCutoff L N : ℝ) ≤ Real.log (realZeroUpperCutoff L N) :=
    Real.log_le_log (by linarith) hzle
  have htilt : realZeroRankinTilt L N ≤ 2 / Real.log (realZeroPrimeCutoff L N : ℝ) := by
    unfold realZeroRankinTilt
    exact div_le_div_of_nonneg_left (by norm_num) hlogz hlogle
  have htilt0 : 0 ≤ 2 / Real.log (realZeroPrimeCutoff L N : ℝ) := by positivity
  have hsub : P ⊆ LambertDigits.Digits.Foundation.Resonant.middleWindow 0 (realZeroPrimeCutoff L N) := by
    intro p hp
    obtain ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp (hP hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos, hpz⟩, hprime⟩
  have hsum : (∑ p ∈ P, ((p : ℝ) ^ (realZeroRankinTilt L N - 1) - (p : ℝ)⁻¹)) ≤
      ∑ p ∈ LambertDigits.Digits.Foundation.Resonant.middleWindow 0 (realZeroPrimeCutoff L N),
        ((p : ℝ) ^ (2 / Real.log (realZeroPrimeCutoff L N : ℝ) - 1) - (p : ℝ)⁻¹) := by
    calc
      _ ≤ ∑ p ∈ P, ((p : ℝ) ^ (2 / Real.log (realZeroPrimeCutoff L N : ℝ) - 1) - (p : ℝ)⁻¹) := by
        apply sum_le_sum
        intro p hp
        have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (hP hp)).2.one_le
        exact sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hpone (by linarith)) _
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
        have hh := Real.rpow_le_rpow_of_exponent_le hpone
          (show (-1 : ℝ) ≤ 2 / Real.log (realZeroPrimeCutoff L N : ℝ) - 1 by linarith)
        rw [Real.rpow_neg_one] at hh
        linarith
  have hfullN' : (∑ p ∈ LambertDigits.Digits.Foundation.Resonant.middleWindow 0 (realZeroPrimeCutoff L N),
      ((p : ℝ) ^ (2 / Real.log (realZeroPrimeCutoff L N : ℝ) - 1) - (p : ℝ)⁻¹)) ≤ 14 := by
    simpa only [Real.log_exp] using hfullN
  exact hsum.trans hfullN'

/-- Paper: zero:onepoint, unchanged real Rankin window.
-/
theorem realZeroRankinTailBudget {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℝ in atTop, ∀ P : Finset ℕ, P ⊆ (realZeroPrimeCutoff L N).primesLE →
      Real.exp ((∑ p ∈ P, ((p : ℝ) ^ (realZeroRankinTilt L N - 1) - (p : ℝ)⁻¹)) -
        realZeroRankinTilt L N * Real.log ((N : ℝ) ^ theta L)) ≤ rho2 L := by
  filter_upwards [realZeroRankinPrimeSum hL, eventually_ge_atTop 2] with N hsum hN
  intro P hP
  unfold rho2
  apply Real.exp_le_exp.mpr
  rw [realZeroRankinSubtraction hL hN]
  linarith [hsum P hP]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realZeroPrimeCutoffTendsto
#print axioms LambertDigits.Foundations.Analytic.realZeroUpperLogPositive
#print axioms LambertDigits.Foundations.Analytic.realZeroRankinTiltNonnegative
#print axioms LambertDigits.Foundations.Analytic.realZeroRankinSubtraction
#print axioms LambertDigits.Foundations.Analytic.realZeroRankinPrimeSum
#print axioms LambertDigits.Foundations.Analytic.realZeroRankinTailBudget
