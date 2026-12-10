import LambertDigits.Primes.Shifted.ShiftedCountDecomposition

/-! # The complete finite estimate before choosing the sieve scales

The constants are independent of the generating parameter, the real
factor-count threshold, and the two finite cutoffs.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

theorem log_nat_ge_two {N : ℕ} (hN : 64 ≤ N) : 2 ≤ Real.log (N : ℝ) := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he2 : Real.exp 2 ≤ (9 : ℝ) := by
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (3 : ℝ)^2=9 by norm_num] using hh
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hh := Real.log_le_log (Real.exp_pos 2) (he2.trans (show (9 : ℝ) ≤ N by linarith))
  simpa only [Real.log_exp] using hh

/-- `lem:shifted-omega`: the finite sieve, generating-function,
and Rankin estimates with all parameters still arbitrary.
-/
theorem shiftedOmega_finite_bound (s : ℤ) (hs : s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ T : ℕ,
      64 ≤ T → (T : ℝ) ≤ (X : ℝ) ^ (1 / 176 : ℝ) →
      ∀ B : ℕ, 1 ≤ B → B ≤ X → ∀ w : ℝ, 0 < w → w ≤ 1 →
      ∀ k : ℝ, 0 ≤ k →
        (shiftedOmegaCount s X k : ℝ) ≤
          (T : ℝ) + C * w ^ (-k) * (X : ℝ) * (Real.log (T : ℝ)) ^ (w - 2) +
          (B : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3 +
          C * (X : ℝ) * (B : ℝ) ^ (-(Real.log (T : ℝ))⁻¹) *
            (Real.log (T : ℝ)) ^ smoothRankinExponent := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max (4 : ℝ) LambertDigits.Sieve.RelativeSieve.sieveThreshold)
  have hL4 : 4 ≤ L := by
    exact_mod_cast (le_max_left (4 : ℝ) _).trans hL.le
  obtain ⟨Cs, hCs, hprod⟩ := exists_shiftedSievePrimes_log_bound L hL4 s hs
  obtain ⟨Cw, hCw, hweight⟩ := exists_smallSmoothPart_weight_bound
  let K : ℝ := 6 * Cs * Cw
  let D : ℝ := 3 * Real.exp (96 * smoothRankinExponent)
  let C : ℝ := K + D + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, s.natAbs + 64, ?_⟩
  intro X hX T hT hscale B hB hBX w hw0 hw1 k hk
  have hX64 : 64 ≤ X := by omega
  have hXabs : s.natAbs ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hT2 : 2 ≤ T := by omega
  have hlogT := log_nat_ge_two hT
  have hlogX := log_nat_ge_two hX64
  have hlT : 0 < Real.log (T : ℝ) := by linarith
  have hB0 : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  let E : ℝ := (X : ℝ) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 3
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let M : ℝ := 6 * Cs * (X : ℝ) / (Real.log (T : ℝ)) ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hfibre : ∀ b ∈ smallSmoothPartSet T B k,
      ((shiftedPrimeFibre s X T b).card : ℝ) ≤ M * (sieveWeight b / (b : ℝ)) + E := by
    intro b hb
    have hb1 := (mem_Icc.mp (mem_filter.mp hb).1).1
    have hbB := (mem_Icc.mp (mem_filter.mp hb).1).2
    have hbX : b ≤ 2 * X := by omega
    have hlen := progression_length_le hb1 hbX
    have hsw := sieveWeight_nonneg b
    have hP0 : 0 ≤ ∏ p ∈ shiftedSievePrimes L T b s, (1 - 2 / (p : ℝ)) := by
      apply prod_nonneg
      intro p hp
      have hpL := (mem_filter.mp hp).2.1
      have hp4 : (4 : ℝ) < p := by exact_mod_cast hL4.trans_lt hpL
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    calc
      _ ≤ 2 * ((X / b + 1 : ℕ) : ℝ) *
        (∏ p ∈ shiftedSievePrimes L T b s, (1 - 2 / (p : ℝ))) + E :=
        shiftedPrimeFibre_sieve_bound s L X T b hL.le hX1 hlogX (by omega) hscale hb1
      _ ≤ 2 * (3 * (X : ℝ) / b) * (Cs * sieveWeight b / (Real.log (T : ℝ)) ^ 2) + E := by
        gcongr
        exact hprod T b hT2 hb1
      _ = M * (sieveWeight b / (b : ℝ)) + E := by dsimp [M]; ring
  have hsumSmall := sum_le_sum hfibre
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsumSmall
  have hcardSmall : ((smallSmoothPartSet T B k).card : ℝ) ≤ (B : ℝ) :=
    by exact_mod_cast smallSmoothPartSet_card_le T B k
  have hsmall : ((∑ b ∈ smallSmoothPartSet T B k, (shiftedPrimeFibre s X T b).card : ℕ) : ℝ) ≤
      K * w ^ (-k) * (X : ℝ) * (Real.log (T : ℝ)) ^ (w - 2) + (B : ℝ) * E := by
    calc
      _ = ∑ b ∈ smallSmoothPartSet T B k, ((shiftedPrimeFibre s X T b).card : ℝ) := Nat.cast_sum _ _
      _ ≤ M * (∑ b ∈ smallSmoothPartSet T B k, sieveWeight b / (b : ℝ)) +
          ((smallSmoothPartSet T B k).card : ℝ) * E := hsumSmall
      _ ≤ M * (Cw * w ^ (-k) * (Real.log (T : ℝ)) ^ w) + (B : ℝ) * E :=
        add_le_add (mul_le_mul_of_nonneg_left (hweight T B hT2 w hw0 hw1 k) hM)
          (mul_le_mul_of_nonneg_right hcardSmall hE)
      _ = _ := by
        rw [Real.rpow_sub hlT, Real.rpow_two]
        dsimp [M, K]
        ring
  have hlargeFibre : ∀ b ∈ largeSmoothPartSet T B (X + s.natAbs),
      ((shiftedPrimeFibre s X T b).card : ℝ) ≤ 3 * (X : ℝ) * (1 / (b : ℝ)) := by
    intro b hb
    have hbB := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have hbM := (mem_Ioc.mp (mem_filter.mp hb).1).2
    have hb0 : 0 < b := by omega
    have hbX : b ≤ 2 * X := by omega
    have hc : ((shiftedPrimeFibre s X T b).card : ℝ) ≤ ((X / b + 1 : ℕ) : ℝ) :=
      by exact_mod_cast shiftedPrimeFibre_card_le_progression s X T b hb0
    exact hc.trans (by simpa only [div_eq_mul_inv, one_div, mul_one, one_mul] using progression_length_le hb0 hbX)
  have hlargeTail := smooth_reciprocal_tail_log_bound (T := T) (by omega) hlogT hB0
    (largeSmoothPartSet T B (X + s.natAbs))
    (fun b hb => (mem_filter.mp hb).2)
    (fun b hb => by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hb).1).1.le)
  have hlarge : ((∑ b ∈ largeSmoothPartSet T B (X + s.natAbs),
      (shiftedPrimeFibre s X T b).card : ℕ) : ℝ) ≤
      D * (X : ℝ) * (B : ℝ) ^ (-(Real.log (T : ℝ))⁻¹) *
        (Real.log (T : ℝ)) ^ smoothRankinExponent := by
    calc
      _ = ∑ b ∈ largeSmoothPartSet T B (X + s.natAbs),
          ((shiftedPrimeFibre s X T b).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ b ∈ largeSmoothPartSet T B (X + s.natAbs), 3 * (X : ℝ) * (1 / (b : ℝ)) :=
        sum_le_sum hlargeFibre
      _ = (3 * (X : ℝ)) * ∑ b ∈ largeSmoothPartSet T B (X + s.natAbs), 1 / (b : ℝ) :=
        (mul_sum _ _ _).symm
      _ ≤ (3 * (X : ℝ)) * (Real.exp (96 * smoothRankinExponent) *
          (B : ℝ) ^ (-(Real.log (T : ℝ))⁻¹) * (Real.log (T : ℝ)) ^ smoothRankinExponent) :=
        mul_le_mul_of_nonneg_left hlargeTail (by positivity)
      _ = _ := by dsimp [D]; ring
  have hmainC : K * w ^ (-k) * (X : ℝ) * (Real.log (T : ℝ)) ^ (w - 2) ≤
      C * w ^ (-k) * (X : ℝ) * (Real.log (T : ℝ)) ^ (w - 2) := by gcongr
  have htailC : D * (X : ℝ) * (B : ℝ) ^ (-(Real.log (T : ℝ))⁻¹) *
      (Real.log (T : ℝ)) ^ smoothRankinExponent ≤
      C * (X : ℝ) * (B : ℝ) ^ (-(Real.log (T : ℝ))⁻¹) *
      (Real.log (T : ℝ)) ^ smoothRankinExponent := by gcongr
  have hdecomp : (shiftedOmegaCount s X k : ℝ) ≤ (T : ℝ) +
      ((∑ b ∈ smallSmoothPartSet T B k, (shiftedPrimeFibre s X T b).card : ℕ) : ℝ) +
      ((∑ b ∈ largeSmoothPartSet T B (X + s.natAbs), (shiftedPrimeFibre s X T b).card : ℕ) : ℝ) :=
    by exact_mod_cast shiftedOmegaCount_le_fibres s X T B k
  dsimp [E] at hsmall
  linarith

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.log_nat_ge_two
#print axioms LambertDigits.Primes.Shifted.shiftedOmega_finite_bound
