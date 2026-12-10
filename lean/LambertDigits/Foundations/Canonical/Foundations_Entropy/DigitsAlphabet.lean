import LambertDigits.Foundations.Canonical.Foundations_Entropy.FiniteEntropy

/-! # The exact common alphabets of the actual digit names -/

noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace LambertDigits.Foundations.Entropy

def digitsAlphabet (B r : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ => range B)

theorem digits_alphabet_card (B r : ℕ) : (digitsAlphabet B r).card = B ^ r := by
  simp only [digitsAlphabet, Fintype.card_piFinset, card_range,
    prod_const, card_univ, Fintype.card_fin]

/-- The words of the actual real number belong to the alphabet without exception. -/
theorem digits_name_mem_alphabet {B : ℕ} (hB : 0 < B) (x : ℝ) (r m : ℕ) :
    name (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) r m ∈ digitsAlphabet B r := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_range.mpr (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt_lt hB x (m + j.val))

theorem digits_alphabet_rate_eq (B : ℕ) {r : ℕ} (hr : 0 < r) :
    logb 2 ((B ^ r : ℕ) : ℝ) / (r : ℝ) = logb 2 B := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Nat.cast_pow, logb, log_pow, logb]
  field_simp [hr0, (log_pos one_lt_two).ne']
  <;> ring

/-- The entropy of the digit alphabet is exactly log₂ B. -/
theorem digits_alphabet_rate_tendsto (B : ℕ) :
    Tendsto (fun r : ℕ => logb 2 ((B ^ r : ℕ) : ℝ) / (r : ℝ)) atTop
      (𝓝 (logb 2 B)) := by
  have heq : (fun _ : ℕ => logb 2 B) =ᶠ[atTop]
      (fun r : ℕ => logb 2 ((B ^ r : ℕ) : ℝ) / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    exact (digits_alphabet_rate_eq B (by omega : 0 < r)).symm
  exact tendsto_const_nhds.congr' heq

#print axioms digits_alphabet_card
#print axioms digits_name_mem_alphabet
#print axioms digits_alphabet_rate_tendsto

end LambertDigits.Foundations.Entropy
