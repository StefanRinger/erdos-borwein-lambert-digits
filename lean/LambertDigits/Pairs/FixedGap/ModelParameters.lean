import LambertDigits.Pairs.FixedGap.Assumptions
import LambertDigits.Pairs.FixedGap.Progressions
import LambertDigits.Arithmetic.Model.ModulusBounds
import LambertDigits.Sieve.Endpoints

/-!
# The literal growing modulus and the actual two-site model

The fixed-gap parameters agree exactly with the existing arithmetic
parameter library. Its logarithmic modulus estimate is reused. The
closed pair-model theorem is then applied at N=u and ξ=log log u.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: app:proof-single-gap (Appendix C.2), the prime cutoff
is exactly the existing inclusive prime set. -/
theorem smallPrimesEqPrimesLE (u : ℝ) :
    smallPrimes u = (primeCutoff u).primesLE := by
  ext p
  simp only [smallPrimes, mem_filter, mem_range, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨Nat.lt_succ_iff.mp hp, hprime⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨Nat.lt_succ_iff.mpr hp, hprime⟩

/-- Paper: app:proof-single-gap (Appendix C.2), the literal model
period agrees with the existing arithmetic product, with unchanged caps. -/
theorem modelPeriodEqArithmeticPeriod (u : ℝ) :
    modelPeriod u = LambertDigits.Arithmetic.Model.PaperParameter.Q u := by
  unfold modelPeriod
  rw [smallPrimesEqPrimesLE]
  rfl

/-- Paper: app:proof-single-gap (Appendix C.2), the actual Poisson
parameter is the already defined reciprocal prime-window sum. -/
theorem modelMeanEqArithmeticMean (u : ℝ) :
    modelMean u = mean (modelPrimes u) := rfl

/-- Paper: app:proof-single-gap (Appendix C.2), nonnegativity of the
actual Poisson parameter, even before the asymptotic window is nonempty. -/
theorem modelMeanNonnegative (u : ℝ) : 0 ≤ modelMean u := by
  exact sum_nonneg (fun p hp => by positivity)

/-- Paper: app:proof-single-gap (Appendix C.2), the actual central
Skellam mass is strictly positive on every scale. -/
theorem centralMassPositive (u : ℝ) : 0 < centralMass u :=
  skellamMassZeroPositive (modelMeanNonnegative u)

/-- Paper: lem:sg-progressions (Lemma C.2), the model period is
smaller than every fixed positive power of u, through all real scales. -/
theorem modelPeriodEventuallyBounded (a : ℝ) (ha : 0 < a) :
    ∀ᶠ u : ℝ in atTop, (modelPeriod u : ℝ) ≤ u ^ a := by
  filter_upwards [lambdaTendstoAtTop.eventually_ge_atTop 1,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ),
    ((Real.tendsto_exp_div_pow_atTop 13).comp lambdaTendstoAtTop).eventually_ge_atTop (86 / a)]
      with u hlam hnu hu hexp
  have hlam0 : 0 < LambertDigits.Correlation.Interface.lam u := by linarith
  have hu0 : 0 < u := by linarith
  have hpow : (86 / a) * LambertDigits.Correlation.Interface.lam u ^ 13 ≤ Real.exp (LambertDigits.Correlation.Interface.lam u) :=
    (le_div_iff₀ (pow_pos hlam0 13)).mp hexp
  rw [show Real.exp (LambertDigits.Correlation.Interface.lam u) = Real.log u from
    Real.exp_log (Real.log_pos hu)] at hpow
  have hm : 86 * LambertDigits.Correlation.Interface.lam u ^ 13 ≤ a * Real.log u := by
    calc
      _ = a * ((86 / a) * LambertDigits.Correlation.Interface.lam u ^ 13) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow ha.le
  have hlog : Real.log (modelPeriod u : ℝ) ≤ a * Real.log u := by
    rw [modelPeriodEqArithmeticPeriod]
    exact (LambertDigits.Arithmetic.Model.PaperParameter.log_Q_le hlam hnu).trans hm
  have hQpos : (0 : ℝ) < modelPeriod u := by exact_mod_cast modelPeriod_pos u
  rw [Real.rpow_def_of_pos hu0]
  calc
    (modelPeriod u : ℝ) = Real.exp (Real.log (modelPeriod u : ℝ)) :=
      (Real.exp_log hQpos).symm
    _ ≤ Real.exp (a * Real.log u) := Real.exp_le_exp.mpr hlog
    _ = _ := by rw [mul_comm a]

/-- Paper: lem:sg-progressions (Lemma C.2), every actual window
prime lies in the exact model range and is coprime to Q. -/
theorem modelPrimeProperties (u : ℝ) (hu : 0 ≤ u) {p : ℕ}
    (hp : p ∈ modelPrimes u) :
    p.Prime ∧ LambertDigits.Correlation.Interface.lam u ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ u ^ ((LambertDigits.Correlation.Interface.lam u ^ 4)⁻¹) ∧ p.Coprime (modelPeriod u) := by
  obtain ⟨hpTop, hpPrime, hpLow⟩ := mem_filter.mp hp
  refine ⟨hpPrime, ?_, ?_, ?_⟩
  · exact (Nat.le_ceil (LambertDigits.Correlation.Interface.lam u ^ 12)).trans_lt (by exact_mod_cast hpLow)
  · have hpNat : p ≤ ⌊modelUpperEndpoint u⌋₊ := by
      have hpRange := mem_range.mp hpTop
      omega
    have hpReal : (p : ℝ) ≤ (⌊modelUpperEndpoint u⌋₊ : ℝ) := by exact_mod_cast hpNat
    exact hpReal.trans (Nat.floor_le (Real.rpow_nonneg hu _))
  · unfold modelPeriod
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqP : q ≤ primeCutoff u := by
      have hh := (mem_filter.mp hq).1
      exact Nat.lt_succ_iff.mp (mem_range.mp hh)
    have hqp : q < p := hqP.trans_lt hpLow
    have hqPrime : q.Prime := (mem_filter.mp hq).2
    exact (Nat.coprime_of_lt_prime hqPrime.ne_zero hqp hpPrime).pow_right _

/-- Paper: lem:sg-progressions (Lemma C.2), the actual independent
pair coupling on every Q-class. The model theorem is closed; the
threshold may depend on the fixed positive gap b. -/
theorem modelPairCoupling (b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ u : ℝ in atTop, ∀ a : Fin (modelPeriod u),
      Nonempty (LambertDigits.Sieve.TwoShiftsPairCoupling u (LambertDigits.Correlation.Interface.lam u)
        (modelPeriod u) (modelPrimes u) (b : ℤ) a) := by
  obtain ⟨N₀, ξ₀, hN₀, hξ₀, hmodel⟩ := LambertDigits.Sieve.model_lemma26_two_shifts
  filter_upwards [eventually_ge_atTop N₀,
    lambdaTendstoAtTop.eventually_ge_atTop (max ξ₀ 1),
    lambdaTendstoAtTop.eventually_gt_atTop (b : ℝ),
    modelPeriodEventuallyBounded (1 / 8) (by norm_num)] with u hu hlam hgap hQ
  have hu0 : 0 ≤ u := by linarith
  have hlam1 : 1 ≤ LambertDigits.Correlation.Interface.lam u := (le_max_right ξ₀ 1).trans hlam
  have hξ : ξ₀ ≤ LambertDigits.Correlation.Interface.lam u := (le_max_left ξ₀ 1).trans hlam
  have hgap' : |((b : ℤ) : ℝ)| < LambertDigits.Correlation.Interface.lam u ^ 12 := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    exact hgap.trans_le (le_self_pow₀ hlam1 (by decide : (12 : ℕ) ≠ 0))
  exact hmodel u (LambertDigits.Correlation.Interface.lam u) hu hξ (by change LambertDigits.Correlation.Interface.lam u ≤ 2 * LambertDigits.Correlation.Interface.lam u; linarith)
    (modelPeriod u) (modelPeriod_pos u) hQ (modelPrimes u)
    (fun p hp => modelPrimeProperties u hu0 hp) (b : ℤ)
    (by exact_mod_cast (show b ≠ 0 by omega)) hgap'

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.modelPairCoupling
