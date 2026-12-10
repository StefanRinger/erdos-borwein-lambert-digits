import LambertDigits.NumberFields.Binary.TwistedIdeals.SplitAbelBound
import LambertDigits.NumberFields.Binary.TwistedIdeals.PrimeComparison

/-! # The uniform one-sided bound on the actual split-prime reciprocal sum -/
noncomputable section
open LambertDigits.Applications.Classical LambertDigits.Resonance.ZeroBlocks Finset Filter
open scoped Classical Topology
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Qualitative bound: the actual upper bound uniform
in the modulus and character; the exceptional fields are stated literally.
-/
theorem twistedSplitPrime_reciprocal_upper_bound :
    ∃ C X : ℝ, 0 ≤ C ∧ Real.exp 1 ≤ X ∧
      ∀ q : ℕ, ∀ hq : NeZero q, ∀ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ x : ℝ, X ≤ x →
      twistedSplitReciprocalSum K χ x ≤ C * (1 + Real.log (Real.log (3 * (q : ℝ)))) := by
  obtain ⟨A, hA, habel⟩ := twistedSplitPrime_abel_upper_bound K
  obtain ⟨D, X, hD, hX, hcompare⟩ := twistedSplit_primeAbel_comparison K
  refine ⟨A + D, X, add_nonneg hA hD, hX, ?_⟩
  intro q hq χ hχ hnon hnot x hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hX.trans hx)
  have hlogx : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hX.trans hx)
  have hs : 1 < 1 + 1 / Real.log x := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hs2 : 1 + 1 / Real.log x ≤ 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hlogx
    norm_num at this
    rw [one_div]
    linarith
  have hb := habel q hq χ hχ hnon hnot (1 + 1 / Real.log x) hs hs2
  have hc := (abs_le.mp (hcompare q χ hχ x hx)).2
  have ht := loglog_three_mul_nonneg (NeZero.pos q)
  nlinarith [mul_nonneg hD ht]

/-- The actual nonnegative distance contribution of the completely split primes. -/
def twistedSplitCost {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ :=
  ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ idealCompletelySplitPrimes K),
    (1 - realCharacter χ (p : ZMod q)) / (p : ℝ)

theorem twistedSplitCost_eq_sub {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    twistedSplitCost K χ x = activePrimeReciprocalSum (idealCompletelySplitPrimes K) x -
      twistedSplitReciprocalSum K χ x := by
  unfold twistedSplitCost twistedSplitReciprocalSum activePrimeReciprocalSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [sub_div, one_div]

/-- The actual split-prime distance mass has its positive logarithmic main term,
uniformly over every quadratic character whose field is not contained in K. -/
theorem twistedSplitCost_uniform_lower_bound :
    ∃ C X : ℝ, 0 ≤ C ∧ Real.exp 1 ≤ X ∧
      ∀ q : ℕ, ∀ hq : NeZero q, ∀ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic → χ ≠ 1 →
      (¬ Nonempty (quadraticCharacterField q χ →ₐ[ℚ] K)) →
      ∀ x : ℝ, X ≤ x →
      (1 / (Module.finrank ℚ K : ℝ)) * Real.log (Real.log x) -
        C * (1 + Real.log (Real.log (3 * (q : ℝ)))) ≤ twistedSplitCost K χ x := by
  obtain ⟨A, X, hA, hX, hupper⟩ := twistedSplitPrime_reciprocal_upper_bound K
  obtain ⟨D, hD, hM⟩ := idealCompletelySplitPrimes_activeMertens K
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hM
  refine ⟨A + D, max X Y, add_nonneg hA hD, hX.trans (le_max_left _ _), ?_⟩
  intro q hq χ hχ hnon hnot x hx
  have hu := hupper q hq χ hχ hnon hnot x ((le_max_left _ _).trans hx)
  have hm := (abs_le.mp (hY x ((le_max_right _ _).trans hx))).1
  have ht := loglog_three_mul_nonneg (NeZero.pos q)
  rw [twistedSplitCost_eq_sub]
  nlinarith [mul_nonneg hD ht]

end LambertDigits.NumberFields.Binary.TwistedIdeals
