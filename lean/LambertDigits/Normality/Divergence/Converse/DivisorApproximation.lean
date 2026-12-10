import LambertDigits.Foundations.Canonical.Pisot_Geometry.ArithmeticAssembly
import LambertDigits.Normality.Divergence.GeometricTail

/-! Fractional divisor approximation for the converse in Appendix. The periodic cutoff and the exact divisor-counting lemma are reused directly. The finite rearrangement follows the existing absolute-moment argument, with
fractional subadditivity applied before counting divisibility indicators.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: app:active-prime-converse (Section F.7), the exact positive coefficient tail.
-/
def coefficientTailMass (c : ℕ → ℤ) (η : ℝ) (R : ℕ) : ℝ :=
  ∑' d : ℕ, if R < d then |(c d : ℝ)| ^ η / (d : ℝ) else 0

/-- Paper: app:active-prime-converse (Section F.7), positivity of the exact tail.
-/
theorem coefficientTailMass_nonneg (c : ℕ → ℤ) (η : ℝ) (R : ℕ) :
    0 ≤ coefficientTailMass c η R := by
  apply tsum_nonneg
  intro d
  split_ifs <;> positivity

/-- Paper: app:active-prime-converse (Section F.7), summability makes the exact tail vanish.
-/
theorem coefficientTailMass_tendsto_zero {c : ℕ → ℤ} {η : ℝ}
    (hc : Summable (fun d : ℕ => |(c d : ℝ)| ^ η / (d : ℝ))) :
    Tendsto (coefficientTailMass c η) atTop (𝓝 0) := by
  unfold coefficientTailMass
  have h := (LambertDigits.Normality.Divergence.natTail_tendsto_zero hc).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, coefficientTailMass, LambertDigits.Normality.Divergence.natTail,
    Nat.add_one_le_iff] using h

/-- Paper: app:active-prime-converse (Section F.7), the finite fractional divisor bound.
-/
theorem fullDivisorSum_rpow_le_prefix (c : ℕ → ℤ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| ^ η ≤
      ∑ q ∈ Icc 1 N, if q ∣ n then |(c q : ℝ)| ^ η else 0 := by
  have hn0 : n ≠ 0 := by omega
  have heq : n.divisors = (Icc 1 N).filter (fun q => q ∣ n) := by
    ext q
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnN⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, hn0⟩
  unfold LambertDigits.Pisot.Geometry.fullDivisorSum
  rw [Int.cast_sum, heq, ← sum_filter]
  calc
    _ ≤ (∑ q ∈ (Icc 1 N).filter (fun q => q ∣ n), |(c q : ℝ)|) ^ η :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) hη.le
    _ ≤ _ := LambertDigits.Digits.Foundation.Resonant.finite_sum_rpow_le _ _
      (fun q => abs_nonneg (c q : ℝ)) hη hη1

/-- Paper: app:active-prime-converse (Section F.7), uniform fractional mean of a divisor sum.
-/
theorem sum_fullDivisorSum_rpow_le {c : ℕ → ℤ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : Summable (fun d : ℕ => |(c d : ℝ)| ^ η / (d : ℝ))) (N : ℕ) :
    (∑ n ∈ Icc 1 N, |(LambertDigits.Pisot.Geometry.fullDivisorSum c n : ℝ)| ^ η)
      ≤ (N : ℝ) * (∑' d : ℕ, |(c d : ℝ)| ^ η / (d : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
        if q ∣ n then |(c q : ℝ)| ^ η else 0 :=
      sum_le_sum fun n hn => fullDivisorSum_rpow_le_prefix c hη hη1
        (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
    _ = ∑ q ∈ Icc 1 N, ((N / q : ℕ) : ℝ) * |(c q : ℝ)| ^ η := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, sum_const, nsmul_eq_mul, LambertDigits.Averages.card_prefix_multiples]
    _ ≤ ∑ q ∈ Icc 1 N, (N : ℝ) * (|(c q : ℝ)| ^ η / q) := by
      apply sum_le_sum
      intro q _
      calc
        _ ≤ ((N : ℝ) / q) * |(c q : ℝ)| ^ η :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (Real.rpow_nonneg (abs_nonneg _) _)
        _ = _ := by ring
    _ = (N : ℝ) * ∑ q ∈ Icc 1 N, |(c q : ℝ)| ^ η / q := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hc.sum_le_tsum _ (fun _ _ => by positivity)) (Nat.cast_nonneg N)

/-- Paper: app:active-prime-converse (Section F.7), the summable fractional tail coefficients.
-/
theorem summable_divisorCoeffTail_moment {c : ℕ → ℤ} {η : ℝ}
    (hη : 0 < η) (hc : Summable (fun d : ℕ => |(c d : ℝ)| ^ η / (d : ℝ))) (R : ℕ) :
    Summable (fun d : ℕ => |(LambertDigits.Averages.divisorCoeffTail c R d : ℝ)| ^ η / (d : ℝ)) := by
  apply (LambertDigits.Normality.Divergence.summable_natTail_terms hc (R+1)).congr
  intro d
  by_cases hd : R < d <;>
    simp [LambertDigits.Averages.divisorCoeffTail, Nat.add_one_le_iff, hd, Real.zero_rpow hη.ne']

/-- Paper: app:active-prime-converse (Section F.7), the exact tail mass of the remaining divisor coefficients.
-/
theorem divisorCoeffTail_moment_eq (c : ℕ → ℤ) {η : ℝ} (hη : 0 < η) (R : ℕ) :
    (∑' d : ℕ, |(LambertDigits.Averages.divisorCoeffTail c R d : ℝ)| ^ η / (d : ℝ)) =
      coefficientTailMass c η R := by
  apply tsum_congr
  intro d
  by_cases hd : R < d <;>
    simp [LambertDigits.Averages.divisorCoeffTail, hd, Real.zero_rpow hη.ne']

/-- Paper: app:active-prime-converse (Section F.7), the exact positive-prefix fractional approximation.
-/
theorem sum_divisorApproximation_rpow_le {c : ℕ → ℤ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : Summable (fun d : ℕ => |(c d : ℝ)| ^ η / (d : ℝ)))
    {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    (∑ n ∈ Icc 1 N,
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
        LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (n : ℤ) : ℤ) : ℝ)| ^ η)
      ≤ (N : ℝ) * coefficientTailMass c η R := by
  calc
    _ = ∑ n ∈ Icc 1 N,
        |(LambertDigits.Pisot.Geometry.fullDivisorSum (LambertDigits.Averages.divisorCoeffTail c R) n : ℝ)| ^ η := by
      apply sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      rw [LambertDigits.Pisot.Geometry.fullDivisorSum_sub_periodicDivisorCutoff c hR hn0,
        LambertDigits.Pisot.Geometry.fullDivisorSum_eq_c1_add_lambertDivisorSum _ hn0]
      simp only [LambertDigits.Averages.divisorCoeffTail, not_lt_of_ge hR, ↓reduceIte, zero_add]
    _ ≤ (N : ℝ) * ∑' d : ℕ,
        |(LambertDigits.Averages.divisorCoeffTail c R d : ℝ)| ^ η / (d : ℝ) :=
      sum_fullDivisorSum_rpow_le hη hη1 (summable_divisorCoeffTail_moment hη hc R) N
    _ = _ := by rw [divisorCoeffTail_moment_eq c hη R]

/-- Paper: app:active-prime-converse (Section F.7), the uniform mean at every real scale.
-/
theorem divisorApproximation_mean_le {c : ℕ → ℤ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : Summable (fun d : ℕ => |(c d : ℝ)| ^ η / (d : ℝ)))
    {R : ℕ} (hR : 1 ≤ R) {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊,
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
        LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R (n : ℤ) : ℤ) : ℝ)| ^ η) / X
      ≤ coefficientTailMass c η R := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  apply (div_le_iff₀ hX0).2
  calc
    _ ≤ (⌊X⌋₊ : ℝ) * coefficientTailMass c η R :=
      sum_divisorApproximation_rpow_le hη hη1 hc hR _
    _ ≤ X * coefficientTailMass c η R :=
      mul_le_mul_of_nonneg_right (Nat.floor_le hX0.le) (coefficientTailMass_nonneg c η R)
    _ = _ := mul_comm _ _

/-- Paper: transfer:periodic-approximation (Lemma A.10), a positive integer period for every cutoff. -/
theorem periodicDivisorApproximation_periodic (c : ℕ → ℤ) (R : ℕ) :
    0 < (R+1).factorial ∧
      Function.Periodic (LambertDigits.Pisot.Geometry.periodicDivisorCutoff c (R+1)) ((R+1).factorial : ℤ) :=
  ⟨Nat.factorial_pos _, LambertDigits.Pisot.Geometry.periodicDivisorCutoff_periodic c (R+1)⟩

/-- Paper: transfer:periodic-approximation (Lemma A.10), the literal periodic coefficient input for every natural index. -/
theorem periodicDivisorApproximation_input {c : ℕ → ℤ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : Summable (fun d : ℕ => |(c d : ℝ)| ^ η / (d : ℝ))) :
    Tendsto (fun R : ℕ => coefficientTailMass c η (R+1)) atTop (𝓝 0) ∧
      ∀ R N : ℕ,
        (∑ n ∈ Icc 1 N,
          |((LambertDigits.Pisot.Geometry.fullDivisorSum c n -
            LambertDigits.Pisot.Geometry.periodicDivisorCutoff c (R+1) (n : ℤ) : ℤ) : ℝ)| ^ η)
          ≤ coefficientTailMass c η (R+1) * (N : ℝ) := by
  constructor
  · exact (coefficientTailMass_tendsto_zero hc).comp (tendsto_add_atTop_nat 1)
  · intro R N
    simpa only [mul_comm] using sum_divisorApproximation_rpow_le hη hη1 hc
      (show 1 ≤ R+1 by omega) N

end LambertDigits.Normality.Divergence.Converse
