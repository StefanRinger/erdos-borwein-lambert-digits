import LambertDigits.Binary.ArithmeticBudget
import LambertDigits.Binary.PolynomialTail

/-!
# The uniform arithmetic circle truncation estimate

The near sources use the bad-type D-star budget. The distant sources use
one polynomial-geometric majorant for the original and every truncation.
The resulting error tends to zero independently of the cutoff parameters.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary

/-- Exact decomposition of the positive-index series at any finite prefix. -/
theorem seriesValue_eq_prefix_add_coefficientTail {B : ℕ} {g : ℕ → ℤ}
    (hs : Summable (fun n : ℕ+ => (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ))) (N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B g =
      (∑ n ∈ Ioc 0 N, (g n : ℝ) / (B : ℝ) ^ n) +
        coefficientTail (B : ℝ) (fun n => (g n : ℝ)) N := by
  have hsNat : Summable (fun n : ℕ => (g n : ℝ) / (B : ℝ) ^ n) :=
    summable_pnat_iff_summable_nat.mp hs
  have htotal := hsNat.sum_add_tsum_nat_add (N + 1)
  have hpos : (∑' n : ℕ, (g n : ℝ) / (B : ℝ) ^ n) =
      (g 0 : ℝ) + LambertDigits.Resonance.ZeroBlocks.seriesValue B g := by
    simpa only [LambertDigits.Resonance.ZeroBlocks.seriesValue, pow_zero, div_one] using
      (tsum_zero_pnat_eq_tsum_nat hsNat).symm
  have hrange : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [hrange, sum_insert (by simp), pow_zero, div_one, hpos] at htotal
  have htail : (∑' n : ℕ, (g (n + (N + 1)) : ℝ) / (B : ℝ) ^ (n + (N + 1))) =
      coefficientTail (B : ℝ) (fun n => (g n : ℝ)) N := by
    simp only [coefficientTail, Nat.add_assoc]
  rw [htail] at htotal
  linarith

/-- The same polynomial bounds both the full coefficient and every cutoff. -/
theorem coefficients_uniform_polynomial_bound {a : ℕ} (d : GeneralLocalData a)
    {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ≤ exceptionalGrowthConstant d *
      (n : ℝ) ^ ⌈max d.K (a : ℝ)⌉₊ := by
  apply (d.polynomial_bound hn).trans
  apply mul_le_mul_of_nonneg_left _
    ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_exceptionalGrowthConstant d))
  exact pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.ceil_mono (le_max_left _ _))

def arithmeticFourierError {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (P k : ℕ) (h : ℤ) (Y : ℝ) : ℝ :=
  (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
    ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
      LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) -
     LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
      LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut P.primesLE k).coeff)‖) / Y

/-- One vanishing real function, independent of P and k, controls the whole
far-tail contribution in the normalized time window. -/
def arithmeticTailBound {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (h : ℤ) (Y : ℝ) : ℝ :=
  4 * (2 * Real.pi * |(h : ℝ)|) *
    polynomialSqrtTail ((c ^ r : ℕ) : ℝ) (exceptionalGrowthConstant d)
      ⌈max d.K ((c ^ t : ℕ) : ℝ)⌉₊ ⌊4 * Y⌋₊

theorem arithmeticTailBound_tendsto {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (h : ℤ) : Tendsto (arithmeticTailBound (r := r) d h) atTop (𝓝 0) := by
  have hcut : Tendsto (fun Y : ℝ => ⌊4 * Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  unfold arithmeticTailBound
  simpa only [mul_zero, Function.comp_def] using
    ((polynomialSqrtTail_tendsto ((c ^ r : ℕ) : ℝ) (exceptionalGrowthConstant d)
      ⌈max d.K ((c ^ t : ℕ) : ℝ)⌉₊).comp hcut).const_mul
        (4 * (2 * Real.pi * |(h : ℝ)|))

/-- Equation (res-arithmetic-truncation), with an explicit uniform vanishing
remainder instead of a limsup abbreviation. -/
theorem exists_arithmetic_truncation_bound {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P k : ℕ, (∀ p ∈ d.S₀, p ≤ P) →
      ∀ Y : ℝ, 1 ≤ Y →
        arithmeticFourierError (r := r) d P k h Y ≤
          K * Real.sqrt (dStarMomentConstant d.S₀ * badTypeError P k) +
            arithmeticTailBound (r := r) d h Y := by
  obtain ⟨K, hK, hprefix⟩ := exists_arithmetic_prefix_budget d hc hr h
  refine ⟨4 * K, by positivity, ?_⟩
  intro P k hS Y hY
  have hY0 : 0 < Y := by linarith
  have hB : 2 ≤ c ^ r := hc.trans (Nat.le_self_pow (by omega) c)
  have hBr : (1 : ℝ) < (c ^ r : ℕ) := by exact_mod_cast (by omega : 1 < c ^ r)
  let M := Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊
  let N := ⌊4 * Y⌋₊
  let E := ⌈max d.K ((c ^ t : ℕ) : ℝ)⌉₊
  let C := exceptionalGrowthConstant d
  let F := 2 * Real.pi * |(h : ℝ)|
  let T := polynomialSqrtTail ((c ^ r : ℕ) : ℝ) C E N
  have hC : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_exceptionalGrowthConstant d)
  have hF : 0 ≤ F := by positivity
  have hT : 0 ≤ T := polynomialSqrtTail_nonneg hC E N
  have hN : (N : ℝ) ≤ 4 * Y := Nat.floor_le (by linarith)
  have hM : (M.card : ℝ) ≤ 2 * Y := by
    have hcard : M.card ≤ ⌊2 * Y⌋₊ := by simp only [M, Nat.card_Ioc]; omega
    have hc : (M.card : ℝ) ≤ (⌊2 * Y⌋₊ : ℕ) := by exact_mod_cast hcard
    exact hc.trans (Nat.floor_le (by linarith))
  have hsplit := seriesValue_eq_prefix_add_coefficientTail (d.summable_seriesTerms hB) N
  have hsplitcut := seriesValue_eq_prefix_add_coefficientTail
    ((d.cut P.primesLE k).summable_seriesTerms hB) N
  have hper (m : ℕ) (hm : m ∈ M) :
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m *
          LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) (d.cut P.primesLE k).coeff)‖ ≤
      ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m *
          ∑ n ∈ Ioc 0 N, (d.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ)^n) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m *
          ∑ n ∈ Ioc 0 N, ((d.cut P.primesLE k).coeff n : ℝ) / ((c ^ r : ℕ) : ℝ)^n)‖ + 2 * F * T := by
    have hmf : (m : ℝ) ≤ (⌊2 * Y⌋₊ : ℕ) := by exact_mod_cast (mem_Ioc.mp hm).2
    have hmY : (m : ℝ) ≤ 2 * Y := hmf.trans (Nat.floor_le (by linarith))
    have hmN : 2 * m ≤ N := by apply Nat.le_floor; push_cast; linarith
    have ht := scaled_coefficientTail_norm_le hBr hC E
      (fun n => (d.coeff n : ℝ)) (fun n hn => coefficients_uniform_polynomial_bound d hn) m N hmN
    have htcut := scaled_coefficientTail_norm_le hBr hC E
      (fun n => ((d.cut P.primesLE k).coeff n : ℝ))
      (fun n hn => cut_coeff_polynomial_bound d _ k hn) m N hmN
    rw [hsplit, hsplitcut, mul_add, mul_add]
    apply (norm_phaseChar_add_difference_le _ _ _ _).trans
    apply add_le_add le_rfl
    have hchar := LambertDigits.Digits.Laws.norm_phaseChar_sub_le
      ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m * coefficientTail ((c ^ r : ℕ) : ℝ) (fun n => (d.coeff n : ℝ)) N)
      ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m * coefficientTail ((c ^ r : ℕ) : ℝ) (fun n => ((d.cut P.primesLE k).coeff n : ℝ)) N)
    have habs : |((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m * coefficientTail ((c ^ r : ℕ) : ℝ) (fun n => (d.coeff n : ℝ)) N) -
        ((h : ℝ) * ((c ^ r : ℕ) : ℝ)^m * coefficientTail ((c ^ r : ℕ) : ℝ) (fun n => ((d.cut P.primesLE k).coeff n : ℝ)) N)| ≤
        |(h : ℝ)| * (2 * T) := by
      rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sub _ _).trans
      change _ ≤ T at ht htcut
      simp only [Real.norm_eq_abs] at ht htcut
      linarith
    exact hchar.trans (by dsimp [F]; nlinarith [Real.pi_pos])
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hp := hprefix P k N hS M
  change _ / Y ≤ _
  apply (div_le_iff₀ hY0).mpr
  apply hsum.trans
  have hroot : 0 ≤ Real.sqrt (dStarMomentConstant d.S₀ * badTypeError P k) := Real.sqrt_nonneg _
  have hp' := hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hN hK) hroot)
  have ht' := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2 * F * T)
  change _ ≤ _ at hp'
  dsimp [arithmeticTailBound, T, C, E, N, F] at *
  nlinarith

#print axioms seriesValue_eq_prefix_add_coefficientTail
#print axioms arithmeticTailBound_tendsto
#print axioms exists_arithmetic_truncation_bound

end LambertDigits.Binary
