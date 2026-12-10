import LambertDigits.Normality.Divergence.OmegaLogBounds

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:active-mean (Lemma F.4). -/
theorem twoPowOmegaNatMeanBound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Ioc 0 N, (2 : ℝ) ^ ArithmeticFunction.cardFactors n) ≤
        C * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (2 : ℕ) := by
  obtain ⟨Cm, hCm, hM⟩ := primeReciprocalExpBound
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let K : ℝ := 2 / Real.log 2
  let Cb : ℝ := K * Cm
  let C : ℝ := Cb + 1 / (Real.log 2) ^ (2 : ℕ)
  have hK : 0 < K := div_pos (by norm_num) hlog2
  have hCb : 0 < Cb := mul_pos hK hCm
  have hsmall : 0 ≤ 1 / (Real.log (2 : ℝ)) ^ (2 : ℕ) := by positivity
  have hCbC : Cb ≤ C := by dsimp only [C]; linarith
  have hC : 0 < C := hCb.trans_le hCbC
  refine ⟨C, hC, ?_⟩
  intro N hN
  by_cases hN1 : N = 1
  · subst N
    have hsum : (∑ n ∈ Ioc 0 (1 : ℕ),
        (2 : ℝ) ^ ArithmeticFunction.cardFactors n) = 1 := by
      norm_num
    rw [hsum]
    norm_num only [Nat.cast_one, mul_one]
    have hinv : (1 / (Real.log (2 : ℝ)) ^ (2 : ℕ)) *
        (Real.log (2 : ℝ)) ^ (2 : ℕ) = 1 := by
      exact div_mul_cancel₀ _ (pow_ne_zero _ hlog2.ne')
    have hnonneg : 0 ≤ Cb * (Real.log (2 : ℝ)) ^ (2 : ℕ) :=
      mul_nonneg hCb.le (sq_nonneg _)
    dsimp only [C]
    nlinarith
  · have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hlog : 0 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_nonneg (by
        have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith)
    have hT := omegaTwoFactor_le_log N hN
    have hExp := hM N hN2
    have hprod : omegaTwoFactor N *
        Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6) ≤
        (K * Real.log (2 * (N : ℝ))) *
          (Cm * Real.log (2 * (N : ℝ))) :=
      mul_le_mul hT hExp (Real.exp_pos _).le (mul_nonneg hK.le hlog)
    calc
      _ ≤ (N : ℝ) * omegaTwoFactor N *
          Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6) :=
        omegaPrefix_le_exp N
      _ = (N : ℝ) * (omegaTwoFactor N *
          Real.exp ((∑ p ∈ N.primesLE, 1 / (p : ℝ)) + 6)) := by ring
      _ ≤ (N : ℝ) * ((K * Real.log (2 * (N : ℝ))) *
          (Cm * Real.log (2 * (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod hNpos.le
      _ = Cb * (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ (2 : ℕ) := by
        dsimp only [Cb]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCbC hNpos.le) (sq_nonneg _)

/-- Paper: lem:active-mean (Lemma F.4), first bound; equation tail:mean. -/
theorem twoPowOmegaMeanBound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (2 : ℝ) ^ ArithmeticFunction.cardFactors n) ≤
        C * x * (Real.log (2 * x)) ^ (2 : ℕ) := by
  obtain ⟨C, hC, hNat⟩ := twoPowOmegaNatMeanBound
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hNreal : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlog0 : 0 ≤ Real.log (2 * (⌊x⌋₊ : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * (⌊x⌋₊ : ℝ)) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hpow : (Real.log (2 * (⌊x⌋₊ : ℝ))) ^ (2 : ℕ) ≤
      (Real.log (2 * x)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hlog0 hlog 2
  exact (hNat ⌊x⌋₊ hN).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hNle hC.le) hpow
      (sq_nonneg _) (mul_nonneg hC.le hx0))

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.twoPowOmegaNatMeanBound
#print axioms LambertDigits.Normality.Divergence.twoPowOmegaNatMeanBound
#check LambertDigits.Normality.Divergence.twoPowOmegaMeanBound
#print axioms LambertDigits.Normality.Divergence.twoPowOmegaMeanBound
