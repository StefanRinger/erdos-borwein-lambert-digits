import LambertDigits.NumberFields.Galois.ArithmeticTruncationError
import LambertDigits.NumberFields.Galois.SeriesRemainderAdapter
import LambertDigits.Foundations.Canonical.Binary.PhasesTruncation

/-! Uniform truncation error for the complete partially active series. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeArithmeticFourierError (r P k : ℕ) (hk : 1 ≤ k) (h : ℤ) (Y : ℝ) : ℝ :=
  (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
    ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
      LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) -
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
        LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut P.primesLE k hk).factors.coeff)‖) / Y

def activeArithmeticTailBound (r : ℕ) (h : ℤ) (Y : ℝ) : ℝ :=
  4 * (2 * Real.pi * |(h : ℝ)|) * polynomialSqrtTail ((c ^ r : ℕ) : ℝ)
    (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊ ⌊4 * Y⌋₊

theorem activeArithmeticTailBound_tendsto (r : ℕ) (h : ℤ) :
    Tendsto (d.activeArithmeticTailBound r h) atTop (𝓝 0) := by
  have hN : Tendsto (fun Y : ℝ => ⌊4 * Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  unfold activeArithmeticTailBound
  simpa only [Function.comp_def, mul_zero] using
    ((polynomialSqrtTail_tendsto ((c ^ r : ℕ) : ℝ)
      (∏ p ∈ d.factors.S₀, d.factors.C p) ⌈d.factors.K⌉₊).comp hN).const_mul
      (4 * (2 * Real.pi * |(h : ℝ)|))

theorem exists_active_arithmetic_truncation_bound (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P k : ℕ) (hk : 1 ≤ k),
      (∀ p ∈ d.factors.S₀, p ≤ P) → ∀ Y : ℝ, 1 ≤ Y →
      d.activeArithmeticFourierError r P k hk h Y ≤
        K * Real.sqrt (dStarMomentConstant d.factors.S₀ * badTypeError P k) +
          d.activeArithmeticTailBound r h Y := by
  obtain ⟨K, hK, hprefix⟩ := d.exists_active_arithmetic_prefix_budget r hr h
  refine ⟨4 * K, by positivity, ?_⟩
  intro P k hk hS Y hY
  have hY0 : 0 < Y := by linarith
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow (by omega) c)
  let M := Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let N := ⌊4 * Y⌋₊
  let C : ℝ := ∏ p ∈ d.factors.S₀, d.factors.C p
  let T := polynomialSqrtTail ((c ^ r : ℕ) : ℝ) C ⌈d.factors.K⌉₊ N
  let F := 2 * Real.pi * |(h : ℝ)|
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_prod₀ (fun p hp => d.factors.one_le_C p hp))
  have hT : 0 ≤ T := polynomialSqrtTail_nonneg hC _ _
  have hF : 0 ≤ F := by positivity
  have hN : (N : ℝ) ≤ 4 * Y := Nat.floor_le (by linarith)
  have hM : (M.card : ℝ) ≤ 2 * Y := by
    have hm : M.card ≤ ⌊2 * Y⌋₊ := by simp only [M, Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith))
  have hsource (m : ℕ) (hm : m ∈ M) : 2 * m ≤ N := by
    have hm' : (m : ℝ) ≤ 2 * Y :=
      (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))
    apply Nat.le_floor
    push_cast
    linarith
  have hs := finite_series_error_le_prefix hB hC ⌈d.factors.K⌉₊
    d.factors.coeff (d.cut P.primesLE k hk).factors.coeff
    (d.factors.summable_seriesTerms hB) ((d.cut P.primesLE k hk).factors.summable_seriesTerms hB)
    (fun n hn => d.factors.polynomial_bound hn)
    (fun n hn => (d.cut P.primesLE k hk).factors.polynomial_bound hn) h N M hsource
  have hp := hprefix P k N hk hS M
  have hp' := hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN hK) (Real.sqrt_nonneg _))
  have ht' := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2 * F * T)
  change _ / Y ≤ _
  apply (div_le_iff₀ hY0).mpr
  dsimp only [activeArithmeticTailBound, T, C, F, N, M] at *
  nlinarith

/-- Every original phase has the same bound, with its fixed normalization factor. -/
theorem exists_active_phase_truncation_bound (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P k : ℕ) (hk : 1 ≤ k),
      (∀ p ∈ d.factors.S₀, p ≤ P) → ∀ ψ : ℕ, ∀ Y : ℝ, 1 ≤ Y →
      ‖phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff) h Y -
        phaseFourierScaleMean (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut P.primesLE k hk).factors.coeff) h Y‖ ≤
      K * Real.sqrt (dStarMomentConstant d.factors.S₀ * badTypeError P k) +
        (phasePeriod r t : ℝ) * d.activeArithmeticTailBound r h Y := by
  obtain ⟨K, hK, hbound⟩ := d.exists_active_arithmetic_truncation_bound r hr h
  refine ⟨(phasePeriod r t : ℝ) * K, by positivity, ?_⟩
  intro P k hk hS ψ Y hY
  apply (phaseFourierScaleMean_difference_le (c ^ r) (phasePeriod r t) ψ _ _ h
    (by linarith : 0 < Y)).trans
  simpa only [activeArithmeticFourierError, mul_add, mul_assoc] using
    mul_le_mul_of_nonneg_left (hbound P k hk hS Y hY)
      (Nat.cast_nonneg (phasePeriod r t) : (0 : ℝ) ≤ phasePeriod r t)

#print axioms activeArithmeticTailBound_tendsto
#print axioms exists_active_arithmetic_truncation_bound
#print axioms exists_active_phase_truncation_bound
end LambertDigits.NumberFields.Galois.PartiallyActiveData
