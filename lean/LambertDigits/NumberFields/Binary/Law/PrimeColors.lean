import LambertDigits.NumberFields.Binary.LawFoundations

/-! # The canonical finite colors of the actual prime exponents -/
noncomputable section
open scoped Classical
namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveFactors
variable {a : ℕ} (d : PartiallyActiveFactors a)

/-- Inactive primes receive color zero; every active prime keeps its actual weight. -/
def primeColor (p : ℕ) : Fin (d.maxMultiplier + 1) :=
  if h : p ∈ d.P₀ then ⟨d.primeMultiplier p, Nat.lt_succ_of_le (d.primeMultiplier_le p h)⟩
  else 0

@[simp] theorem primeColor_active {p : ℕ} (hp : p ∈ d.P₀) :
    (d.primeColor p).val = d.primeMultiplier p := by simp [primeColor, hp]

@[simp] theorem primeColor_inactive {p : ℕ} (hp : p ∉ d.P₀) :
    (d.primeColor p).val = 0 := by simp [primeColor, hp]

theorem primeColor_val (p : ℕ) :
    (d.primeColor p).val = if p ∈ d.P₀ then d.primeMultiplier p else 0 := by
  by_cases hp : p ∈ d.P₀ <;> simp [hp]

theorem primeColor_pos_iff (p : ℕ) : 0 < (d.primeColor p).val ↔ p ∈ d.P₀ := by
  by_cases hp : p ∈ d.P₀
  · simp [hp, d.primeMultiplier_pos p hp]
  · simp [hp]

end PartiallyActiveFactors
end LambertDigits.NumberFields.Binary.Law
