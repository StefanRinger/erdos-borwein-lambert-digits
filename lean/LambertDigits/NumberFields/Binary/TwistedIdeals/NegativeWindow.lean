import LambertDigits.NumberFields.Binary.TwistedIdeals.SplitPrimeBound

/-! # The actual negative-character mass above the modulus cutoff -/
noncomputable section
open LambertDigits.Applications.Classical LambertDigits.Resonance.ZeroBlocks Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine negative character primes in a literal reciprocal window. -/
def negativeSplitWindow (Q x : ℝ) : ℝ :=
  ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p : ℕ => Q < (p : ℝ) ∧
      p ∈ idealCompletelySplitPrimes K ∧ χ (p : ZMod q) = -1), 1 / (p : ℝ)

theorem character_prime_ne_zero_above_modulus {p : ℕ} (hp : p.Prime)
    {Q : ℝ} (hQ : (q : ℝ) ≤ Q) (hpQ : Q < (p : ℝ)) : χ (p : ZMod q) ≠ 0 := by
  have hpq : q < p := by exact_mod_cast hQ.trans_lt hpQ
  apply MulChar.apply_ne_zero_iff.mpr
  rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
  exact fun h => (not_le_of_gt hpq) (Nat.le_of_dvd (NeZero.pos q) h)

theorem twistedSplitCost_le_small_and_negative (hχ : χ.IsQuadratic)
    (Q x : ℝ) (hQ : (q : ℝ) ≤ Q) :
    twistedSplitCost K χ x ≤ 2 * activePrimeReciprocalSum Set.univ Q +
      2 * negativeSplitWindow K χ Q x := by
  have hQ0 : 0 ≤ Q := (Nat.cast_nonneg q).trans hQ
  let S : Finset ℕ := (⌊x⌋₊).primesLE
  have hpoint : ∀ p ∈ S,
      (if p ∈ idealCompletelySplitPrimes K then (1 - realCharacter χ (p : ZMod q)) / (p : ℝ) else 0) ≤
      (if (p : ℝ) ≤ Q then 2 / (p : ℝ) else 0) +
        (if Q < (p : ℝ) ∧ p ∈ idealCompletelySplitPrimes K ∧ χ (p : ZMod q) = -1
          then 2 / (p : ℝ) else 0) := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    by_cases hsmall : (p : ℝ) ≤ Q
    · have hnot : ¬ Q < (p : ℝ) := not_lt.mpr hsmall
      simp only [if_pos hsmall, hnot, false_and, if_false, add_zero]
      by_cases hsplit : p ∈ idealCompletelySplitPrimes K
      · rw [if_pos hsplit]
        apply div_le_div_of_nonneg_right _ hp0.le
        have hh := (abs_le.mp (realCharacter_abs_le_one χ hχ (p : ZMod q))).1
        linarith
      · rw [if_neg hsplit]
        positivity
    · have hlarge : Q < (p : ℝ) := lt_of_not_ge hsmall
      have hnz := character_prime_ne_zero_above_modulus χ hpp hQ hlarge
      rcases (hχ (p : ZMod q)).resolve_left hnz with hc | hc <;>
        by_cases hsplit : p ∈ idealCompletelySplitPrimes K <;>
        norm_num [hsmall, hlarge, hsplit, realCharacter, hc]
  have hhead : (∑ p ∈ S, if (p : ℝ) ≤ Q then 2 / (p : ℝ) else 0) ≤
      2 * activePrimeReciprocalSum Set.univ Q := by
    rw [← Finset.sum_filter]
    have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ Q) ⊆ (⌊Q⌋₊).primesLE := by
      intro p hp
      obtain ⟨hpS, hpQ⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hQ0).mpr hpQ, (Nat.mem_primesLE.mp hpS).2⟩
    calc
      _ ≤ ∑ p ∈ (⌊Q⌋₊).primesLE, 2 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => by positivity)
      _ = _ := by simp [activePrimeReciprocalSum, Finset.mul_sum, div_eq_mul_inv]
  unfold twistedSplitCost
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p ∈ S, ((if (p : ℝ) ≤ Q then 2 / (p : ℝ) else 0) +
        (if Q < (p : ℝ) ∧ p ∈ idealCompletelySplitPrimes K ∧ χ (p : ZMod q) = -1
          then 2 / (p : ℝ) else 0)) := Finset.sum_le_sum hpoint
    _ = (∑ p ∈ S, if (p : ℝ) ≤ Q then 2 / (p : ℝ) else 0) +
        2 * negativeSplitWindow K χ Q x := by
      rw [Finset.sum_add_distrib, negativeSplitWindow, Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp [div_eq_mul_inv]
    _ ≤ _ := add_le_add hhead le_rfl

omit χ in
/-- The literal negative-character split-prime window has the required uniform
lower bound after removing every prime below any cutoff at least the modulus. -/
theorem negativeSplitWindow_uniform_lower_bound [IsGalois ℚ K] :
    ∃ C X : ℝ, 0 ≤ C ∧ Real.exp 1 ≤ X ∧
      ∀ q : ℕ, ∀ hq : NeZero q, ∀ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ Q x : ℝ, (q : ℝ) ≤ Q → X ≤ x →
      (1 / (2 * (Module.finrank ℚ K : ℝ))) * Real.log (Real.log x) -
        C * (1 + Real.log (Real.log (3 * (q : ℝ)))) - activePrimeReciprocalSum Set.univ Q ≤
          negativeSplitWindow K χ Q x := by
  obtain ⟨C, X, hC, hX, h⟩ := twistedSplitCost_uniform_lower_bound K
  refine ⟨C / 2, X, by positivity, hX, ?_⟩
  intro q hq χ hχ hnon hnot Q x hQ hx
  have hlo := h q hq χ hχ hnon hnot x hx
  have hhi := twistedSplitCost_le_small_and_negative K χ hχ Q x hQ
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have he : (2 : ℝ) * (1 / (2 * (Module.finrank ℚ K : ℝ))) = 1 / (Module.finrank ℚ K : ℝ) := by
    field_simp
  nlinarith [congrArg (fun z : ℝ => z * Real.log (Real.log x)) he]

end LambertDigits.NumberFields.Binary.TwistedIdeals
