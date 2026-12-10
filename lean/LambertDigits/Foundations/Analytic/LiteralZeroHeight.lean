import LambertDigits.Foundations.Analytic.RealRankinBudget
import LambertDigits.Foundations.Analytic.LiteralHeightWeight

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks
set_option backward.isDefEq.respectTransparency false

/-- Paper: zero:onepoint, exactly the printed height: every ordinary prime contributes the full sum of v for all prime powers dividing m.
-/
def literalZeroHeight {a : ℕ} (d : MStarDataDiv a) (c w m : ℕ) : ℝ :=
  Real.log d.growthConstant / Real.log (c : ℝ) +
    (Real.log d.K / Real.log (c : ℝ)) *
      (((∑ p ∈ d.S₀, m.factorization p) +
        ∑ p ∈ w.primesLE \ d.S₀, ∑ v ∈ Icc 2 (m.factorization p), v : ℕ) : ℝ)

/-- Paper: zero:onepoint, the finite prefix cap equals each actual valuation.
-/
theorem literalPrefixValuation {p m X : ℕ} (hp : p.Prime) (hm : m ∈ Ioc 0 X) :
    LambertDigits.Resonance.ZeroBlocks.cappedValuation p (X + 3) m = m.factorization p := by
  have hno := LambertDigits.Digits.Foundation.Resonant.noSmallOverflow_of_prefix (T := p) hm p
    (LambertDigits.Digits.Foundation.Resonant.mem_smallPrimeWindow.mpr ⟨hp, le_rfl⟩)
  exact LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_factorization hp
    (Nat.ne_of_gt (mem_Ioc.mp hm).1) (by omega) hno

/-- Paper: zero:onepoint, the full ordinary divisor-indicator sum agrees exactly with its finite prefix cap.
-/
theorem literalPrimePowerPrefix {p m X : ℕ} (hp : p.Prime) (hm : m ∈ Ioc 0 X) :
    (∑ v ∈ Icc 2 (m.factorization p), (v : ℝ)) =
      ∑ v ∈ Icc 2 (X + 3 - 1), if p ^ v ∣ m then (v : ℝ) else 0 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (mem_Ioc.mp hm).1
  have hno := LambertDigits.Digits.Foundation.Resonant.noSmallOverflow_of_prefix (T := p) hm p
    (LambertDigits.Digits.Foundation.Resonant.mem_smallPrimeWindow.mpr ⟨hp, le_rfl⟩)
  have hv : m.factorization p < X + 3 :=
    lt_of_not_ge (fun h => hno ((hp.pow_dvd_iff_le_factorization hm0).mpr h))
  have hset : (Icc 2 (X + 3 - 1)).filter (fun v => p ^ v ∣ m) =
      Icc 2 (m.factorization p) := by
    ext v
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hm0]
    omega
  rw [← sum_filter, hset]

/-- Paper: zero:onepoint, the full printed ordinary contribution is bounded by the positive finite divisor weight.
-/
theorem literalOrdinaryHeightLeWeight {a : ℕ} (d : MStarDataDiv a) (w : ℕ)
    {m X : ℕ} (hm : m ∈ Ioc 0 X) :
    ((∑ p ∈ w.primesLE \ d.S₀, ∑ v ∈ Icc 2 (m.factorization p), v : ℕ) : ℝ) ≤
      ∑ p ∈ w.primesLE, ∑ v ∈ Icc 2 (X + 3 - 1),
        if p ^ v ∣ m then (v : ℝ) else 0 := by
  push_cast
  calc
    _ = ∑ p ∈ w.primesLE \ d.S₀, ∑ v ∈ Icc 2 (X + 3 - 1),
        if p ^ v ∣ m then (v : ℝ) else 0 := by
      apply sum_congr rfl
      intro p hp
      exact literalPrimePowerPrefix (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) hm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro p hp hn
      exact sum_nonneg (fun v hv => by split_ifs <;> positivity)

/-- Paper: zero:onepoint, the complete printed hat h is bounded by the full exponent-weighted divisor sum.
-/
theorem literalZeroHeightLeWeight {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (w : ℕ) {m X : ℕ} (hm : m ∈ Ioc 0 X) :
    literalZeroHeight d c w m ≤ LiteralHeightWeight.weight d c w (X + 3) m := by
  have hk : 0 ≤ Real.log d.K / Real.log (c : ℝ) := div_nonneg
    (Real.log_nonneg (by linarith [d.two_le_K]))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c by omega)))
  have he : (∑ p ∈ d.S₀, (m.factorization p : ℝ)) =
      ∑ p ∈ d.S₀, (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (X + 3) m : ℝ) := by
    apply sum_congr rfl
    intro p hp
    exact congrArg Nat.cast (literalPrefixValuation (d.S₀_prime p hp) hm).symm
  have hsmall := literalOrdinaryHeightLeWeight d w hm
  rw [LiteralHeightWeight.weight_eq]
  unfold literalZeroHeight
  push_cast at hsmall ⊢
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (le_of_eq he) hsmall) hk)

/-- Paper: zero:onepoint, nonnegativity of the complete printed height.
-/
theorem literalZeroHeightNonnegative {a c : ℕ} (d : MStarDataDiv a)
    (hc : 2 ≤ c) (w m : ℕ) : 0 ≤ literalZeroHeight d c w m := by
  have hC := Real.log_nonneg d.one_le_growthConstant
  have hK := Real.log_nonneg (by linarith [d.two_le_K] : 1 ≤ d.K)
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hlog := Real.log_nonneg hc'
  unfold literalZeroHeight
  positivity

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.literalPrefixValuation
#print axioms LambertDigits.Foundations.Analytic.literalPrimePowerPrefix
#print axioms LambertDigits.Foundations.Analytic.literalOrdinaryHeightLeWeight
#print axioms LambertDigits.Foundations.Analytic.literalZeroHeightLeWeight
#print axioms LambertDigits.Foundations.Analytic.literalZeroHeightNonnegative
