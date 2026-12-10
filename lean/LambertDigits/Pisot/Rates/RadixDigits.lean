import LambertDigits.Pisot.Geometry.GreedyPrefix
import LambertDigits.Rates.Positions
import LambertDigits.Rates.Definitions

/-! # The greedy digits after the original radix point

`thm:rate-pisot`: the normalizing prefix is removed exactly, for
every choice of a sufficiently large normalizing power.
-/

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Rates LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical

namespace LambertDigits.Pisot.Rates

/-- The greedy digits of the absolute value after its original radix point. -/
def radixDigit (β t : ℝ) (n : ℕ) : ℕ :=
  greedyDigit β (normalizedValue β t) (n + normalizationExponent β t)

/-- The digits after the original radix point are independent of the
normalizing exponent, including the greedy boundary convention. -/
theorem radixDigit_eq_of_normalizing_power {β t : ℝ} (hβ : 1 < β)
    (M : ℕ) (hM : |t| < β ^ M) (n : ℕ) :
    radixDigit β t n = greedyDigit β (|t| / β ^ M) (n + M) := by
  have hle : normalizationExponent β t ≤ M := by
    have hex : ∃ K : ℕ, |t| < β ^ K := ⟨M, hM⟩
    rw [normalizationExponent, dif_pos hex]
    exact Nat.find_min' hex hM
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hx := normalizedValue_mem_Ico hβ t
  have heq : |t| / β ^ M = normalizedValue β t / β ^ k := by
    rw [hk, pow_add, div_mul_eq_div_div]
    rfl
  have hiter := betaMap_iterate_div_pow hβ hx.1 hx.2 k
  have hd := greedyDigit_iterate β (normalizedValue β t / β ^ k)
    k (n + normalizationExponent β t)
  rw [hiter] at hd
  rw [heq]
  simpa only [radixDigit, hk, Nat.add_assoc] using hd

/-- A fixed shift of the start positions has a word-length independent
dyadic discrepancy bound. -/
theorem wordFrequency_shift_abs_le (a : ℕ → ℕ) (k r : ℕ)
    {Y : ℝ} (hY : 2 ≤ Y) (w : Fin r → ℕ) :
    |wordFrequency (fun n => a (n + k)) r Y w - wordFrequency a r Y w| ≤
      2 * (k : ℝ) / Y := by
  rw [wordFrequency_eq_sample _ _ (by linarith),
    wordFrequency_eq_sample _ _ (by linarith)]
  have hname : name (fun n => a (n + k)) r = fun n => name a r (n + k) := by
    funext n i
    simp only [name, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hname]
  exact dyadic_law_shift hY k (name a r) w

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.radixDigit_eq_of_normalizing_power
#print axioms LambertDigits.Pisot.Rates.wordFrequency_shift_abs_le
