import LambertDigits.Divisors.PolynomialWindow
import LambertDigits.Divisors.MomentClosure
import LambertDigits.Divisors.TraceDecay

/-! # The whole forward divisor-tail moment

The positive displacement is controlled before taking its fractional
power. All divisor contributions remain together inside that power.
-/

noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Filter Finset LambertDigits.Applications.Classical LambertDigits.Thin LambertDigits.Averages
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors

/-- The geometrically weighted moment of the whole forward divisor tail. -/
def forwardTailMoment (B : ℕ) (c : ℕ → ℤ) (α : ℝ) (k N : ℕ) : ℝ :=
  ∑' i : ℕ, (((B : ℝ)⁻¹)^α)^(i+1) *
    (positiveDivisorTail c k (N+i+1))^α

/-- Every term of the forward moment is nonnegative. -/
theorem forwardTailMoment_nonneg (B : ℕ) (c : ℕ → ℤ) (α : ℝ) (k N : ℕ) :
    0 ≤ forwardTailMoment B c α k N := by
  apply tsum_nonneg
  intro i
  exact mul_nonneg (pow_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) α) _)
    (Real.rpow_nonneg (positiveDivisorTail_nonneg c k _) α)

/-- The positive forward moment converges for each fixed time. -/
theorem summable_forwardTailMoment {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    {α : ℝ} (hα : 0 < α) {t : ℕ → ℝ}
    (hmean : ∀ R T : ℕ,
      (∑ n ∈ Icc 1 T, (positiveDivisorTail c R n)^α) ≤ t R * (T : ℝ))
    (k N : ℕ) :
    Summable (fun i : ℕ => (((B : ℝ)⁻¹)^α)^(i+1) *
      (positiveDivisorTail c k (N+i+1))^α) := by
  let q : ℝ := ((B : ℝ)⁻¹)^α
  have hB1 : (1 : ℝ) < B := by exact_mod_cast hB
  have hq0 : 0 < q := Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) α
  have hq1 : q < 1 := Real.rpow_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hB1) hα
  have hs0 : Summable (fun i : ℕ => ((i+(N+1) : ℕ) : ℝ)^1 * q^i) :=
    shifted_polynomial_geometric_summable hq0 hq1 1 (N+1)
  have hs : Summable (fun i : ℕ => (t k*q)*(((i+(N+1) : ℕ) : ℝ)^1*q^i)) :=
    hs0.mul_left (t k*q)
  apply hs.of_nonneg_of_le
  · intro i
    exact mul_nonneg (pow_nonneg hq0.le _) (Real.rpow_nonneg (positiveDivisorTail_nonneg c k _) α)
  · intro i
    calc
      _ ≤ q^(i+1) * (t k * ((N+i+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (tail_moment_le_prefix hmean k (by omega)) (pow_nonneg hq0.le _)
      _ = _ := by
        simp only [pow_one, pow_succ]
        push_cast
        ring

/-- Removing finitely many absolute coefficients preserves polynomial growth. -/
theorem CoefficientPolynomialBound.absoluteTail {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) (k : ℕ) :
    CoefficientPolynomialBound (divisorCoeffTail (fun a => |c a|) k) := by
  obtain ⟨C,hC,e,hb⟩ := hc
  refine ⟨C,hC,e,?_⟩
  intro n hn
  by_cases hk : k < n
  · simpa only [divisorCoeffTail, if_pos hk, Int.cast_abs, abs_abs] using hb n hn
  · simp only [divisorCoeffTail, if_neg hk, Int.cast_zero, abs_zero]
    positivity

/-- The absolute tail has exactly the whole positive divisor sum. -/
theorem fullDivisorSum_absoluteTail (c : ℕ → ℤ) (k n : ℕ) :
    (LambertDigits.Pisot.Geometry.fullDivisorSum (divisorCoeffTail (fun a => |c a|) k) n : ℝ) =
      positiveDivisorTail c k n := by
  rw [LambertDigits.Pisot.Geometry.fullDivisorSum, Int.cast_sum, positiveDivisorTail]
  apply sum_congr rfl
  intro a ha
  by_cases hk : k < a <;> simp [divisorCoeffTail, hk]

/-- At a common multiple of the initial divisors, the whole absolute
majorant equals the displacement of the positive tail coefficients. -/
theorem thinMajorant_eq_absoluteTail_displacement (B : ℕ) (c : ℕ → ℤ) (k N : ℕ)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    thinMajorant B c N =
      thinDisplacement B (divisorCoeffTail (fun a => |c a|) k) N := by
  apply tsum_congr
  intro a
  by_cases ha0 : a = 0
  · simp [ha0]
  · by_cases hk : k < a
    · simp [divisorCoeffTail, hk]
    · rw [displacementKernel_eq_zero_of_dvd B (hdiv a (by omega) (by omega))]
      simp

/-- The positive displacement lies below the literal forward tail window. -/
theorem thinMajorant_le_forwardTail {B : ℕ} (hB : 2 ≤ B) {c : ℕ → ℤ}
    (hc : CoefficientPolynomialBound c) (k N : ℕ)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    thinMajorant B c N ≤ ∑' i : ℕ,
      ((B : ℝ)⁻¹)^(i+1) * positiveDivisorTail c k (N+i+1) := by
  let d := divisorCoeffTail (fun a => |c a|) k
  have hd : CoefficientPolynomialBound d := hc.absoluteTail k
  have hl : 0 ≤ lambertSeries B d := by
    apply tsum_nonneg
    intro a
    apply div_nonneg _ (lambert_denominator_nonneg hB a)
    dsimp [d, divisorCoeffTail]
    split_ifs <;> positivity
  rw [thinMajorant_eq_absoluteTail_displacement B c k N hdiv,
    thinDisplacement_eq_window_sub hB hd]
  calc
    windowSeries B d N - lambertSeries B d ≤ windowSeries B d N := sub_le_self _ hl
    _ = _ := by
      apply tsum_congr
      intro i
      rw [fullDivisorSum_absoluteTail]
      simp only [div_eq_mul_inv, ← inv_pow, mul_comm]

/-- Fractional subadditivity controls the complete displacement by the
whole-tail moment; it does not separate the divisor coefficients. -/
theorem thinMajorant_rpow_le_forwardTailMoment {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hc : HasLargeDivisorMoment c α) (k N : ℕ)
    (hdiv : ∀ a : ℕ, 1 ≤ a → a ≤ k → a ∣ N) :
    (thinMajorant B c N)^α ≤ forwardTailMoment B c α k N := by
  obtain ⟨t,ht,hmean⟩ := hc
  have hpoly := coefficientPolynomialBound_of_moment hα ⟨t,ht,hmean⟩
  let f : ℕ → ℝ := fun i => ((B : ℝ)⁻¹)^(i+1)*positiveDivisorTail c k (N+i+1)
  have hf0 : ∀ i, 0 ≤ f i := fun i =>
    mul_nonneg (by positivity) (positiveDivisorTail_nonneg c k _)
  have hpow (i : ℕ) : (f i)^α =
      (((B : ℝ)⁻¹)^α)^(i+1)*(positiveDivisorTail c k (N+i+1))^α := by
    dsimp [f]
    rw [Real.mul_rpow (by positivity) (positiveDivisorTail_nonneg c k _),
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ (B : ℝ)⁻¹) (i+1) α,
      mul_comm ((i+1 : ℕ) : ℝ) α,
      Real.rpow_mul_natCast (by positivity : 0 ≤ (B : ℝ)⁻¹) α (i+1)]
  have hsp : Summable (fun i => (f i)^α) :=
    (summable_forwardTailMoment hB hα hmean k N).congr (fun i => (hpow i).symm)
  have hs : Summable f := LambertDigits.Digits.Foundation.Resonant.summable_of_summable_fractional f hf0 hα hα1 hsp
  calc
    _ ≤ (∑' i, f i)^α := Real.rpow_le_rpow (thinMajorant_nonneg hB c N)
      (thinMajorant_le_forwardTail hB hpoly k N hdiv) hα.le
    _ ≤ ∑' i, (f i)^α :=
      LambertDigits.Digits.Foundation.Resonant.tsum_rpow_le_of_summable f hf0 hα hα1 hs hsp
    _ = _ := tsum_congr hpow

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.forwardTailMoment_nonneg
#print axioms LambertDigits.Divisors.summable_forwardTailMoment
#print axioms LambertDigits.Divisors.CoefficientPolynomialBound.absoluteTail
#print axioms LambertDigits.Divisors.fullDivisorSum_absoluteTail
#print axioms LambertDigits.Divisors.thinMajorant_eq_absoluteTail_displacement
#print axioms LambertDigits.Divisors.thinMajorant_le_forwardTail
#print axioms LambertDigits.Divisors.thinMajorant_rpow_le_forwardTailMoment
