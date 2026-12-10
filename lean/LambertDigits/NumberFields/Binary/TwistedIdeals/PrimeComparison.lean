import LambertDigits.NumberFields.Binary.TwistedIdeals.EulerLog
import LambertDigits.Applications.Classical.AbelMertens

/-! # A uniform signed Abel-to-prefix comparison for the actual character -/
noncomputable section
open LambertDigits.Applications.Classical LambertDigits.Resonance.ZeroBlocks Finset
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def quadraticPlusPrimes : Set ℕ := {p | p ∈ idealCompletelySplitPrimes K ∧ χ (p : ZMod q) = 1}
def quadraticMinusPrimes : Set ℕ := {p | p ∈ idealCompletelySplitPrimes K ∧ χ (p : ZMod q) = -1}

/-- The literal signed reciprocal sum over completely split rational primes. -/
def twistedSplitReciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ idealCompletelySplitPrimes K),
    realCharacter χ (p : ZMod q) / (p : ℝ)

theorem twistedSplitReciprocalSum_eq_difference (hχ : χ.IsQuadratic) (x : ℝ) :
    twistedSplitReciprocalSum K χ x =
      activePrimeReciprocalSum (quadraticPlusPrimes K χ) x -
        activePrimeReciprocalSum (quadraticMinusPrimes K χ) x := by
  unfold twistedSplitReciprocalSum activePrimeReciprocalSum
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rcases hχ (p : ZMod q) with h | h | h <;>
    by_cases hsplit : p ∈ idealCompletelySplitPrimes K <;>
    norm_num [quadraticPlusPrimes, quadraticMinusPrimes, realCharacter, h, hsplit, div_eq_mul_inv]

theorem twistedSplitAbel_eq_difference (hχ : χ.IsQuadratic) {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, twistedSplitPrimeTerm K χ s p) =
      selectedPrimeDirichletSum (quadraticPlusPrimes K χ) s -
        selectedPrimeDirichletSum (quadraticMinusPrimes K χ) s := by
  have hsum (P : Set ℕ) : Summable (fun p : Nat.Primes => if (p : ℕ) ∈ P then ((p : ℕ) : ℝ) ^ (-s) else 0) := by
    apply ((summable_selectedPrimeDirichletTerm P hs).subtype (fun p : ℕ => p.Prime)).congr
    intro p
    simp [selectedPrimeDirichletTerm, p.2]
  rw [selectedPrimeDirichletSum, selectedPrimeDirichletSum,
    ← (hsum _).tsum_sub (hsum _)]
  apply tsum_congr
  intro p
  rcases hχ ((p : ℕ) : ZMod q) with h | h | h <;>
    by_cases hsplit : (p : ℕ) ∈ idealCompletelySplitPrimes K <;>
    norm_num [twistedSplitPrimeTerm, quadraticPlusPrimes, quadraticMinusPrimes, realCharacter, h, hsplit]

theorem twistedSplit_primeAbel_comparison :
    ∃ C X : ℝ, 0 ≤ C ∧ Real.exp 1 ≤ X ∧
      ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic →
      ∀ x : ℝ, X ≤ x →
      |twistedSplitReciprocalSum K χ x -
        (∑' p : Nat.Primes, twistedSplitPrimeTerm K χ (1 + 1 / Real.log x) p)| ≤ C := by
  obtain ⟨C, X, hC, hX, h⟩ := exists_uniform_primeAbel_comparison
  refine ⟨2 * C, X, by positivity, hX, ?_⟩
  intro q χ hχ x hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le (hX.trans hx)
  have hs : 1 < 1 + 1 / Real.log x := lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hx1))
  rw [twistedSplitReciprocalSum_eq_difference K χ hχ,
    twistedSplitAbel_eq_difference K χ hχ hs]
  have hp := h (quadraticPlusPrimes K χ) x hx
  have hm := h (quadraticMinusPrimes K χ) x hx
  calc
    _ = |(activePrimeReciprocalSum (quadraticPlusPrimes K χ) x -
          selectedPrimeDirichletSum (quadraticPlusPrimes K χ) (1 + 1 / Real.log x)) -
        (activePrimeReciprocalSum (quadraticMinusPrimes K χ) x -
          selectedPrimeDirichletSum (quadraticMinusPrimes K χ) (1 + 1 / Real.log x))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

end LambertDigits.NumberFields.Binary.TwistedIdeals
