/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Normalization
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.LocalFactors

/-! # Extending the literal prime prescription without changing a prefix

The complete original prime-power sequences are kept at primes below the
prefix cutoff. Ordinary multiplicativity suffices. The construction is used
only in the normalized case; the multiplicative zero case is treated by its
identically vanishing sums.
-/

noncomputable section
open scoped Classical BigOperators
namespace LambertDigits.Correlation.Interface

/-- Paper: prop:half-import (Proposition E.16), the prefix prescription only through 2X. -/
def PrefixPrimeValues (P₀ : Set ℕ) (A X : ℝ) (g : ℕ → ℂ) (θ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → lam X ^ A < (p : ℝ) → (p : ℝ) ≤ 2*X →
    g p = ePhase (if p ∈ P₀ then θ else 0)

end LambertDigits.Correlation.Interface
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations

/-- Paper: prop:half-import (Proposition E.16), retaining all original local prime-power data below Y. -/
def primePrescriptionExtension (g : ℕ → ℂ) (Y : ℝ) (P₀ : Set ℕ) (θ : ℝ) : ℕ → ℂ :=
  fromPrimePowers (fun p k =>
    if (p : ℝ) ≤ Y then g (p ^ k) else ePhase (if p ∈ P₀ then θ else 0) ^ k)

/-- Paper: prop:half-import (Proposition E.16), the extended function remains bounded and multiplicative. -/
theorem primePrescriptionExtension_positiveBounded {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) (Y : ℝ) (P₀ : Set ℕ) (θ : ℝ) :
    PositiveBoundedMultiplicative (primePrescriptionExtension g Y P₀ θ) := by
  refine ⟨?_, fromPrimePowers_multiplicative _⟩
  apply fromPrimePowers_oneBounded
  intro p k hp hk
  by_cases hpY : (p : ℝ) ≤ Y
  · simp only [hpY, ↓reduceIte]
    exact hg.1 _ (pow_pos hp.pos k)
  · simp only [hpY, ↓reduceIte, norm_pow]
    have he : ‖ePhase (if p ∈ P₀ then θ else 0)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [he, one_pow]

/-- Paper: prop:half-import (Proposition E.16), the extension is exactly unchanged on positive integers at most Y. -/
theorem primePrescriptionExtension_eq {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) (hone : g 1 = 1)
    (Y : ℝ) (P₀ : Set ℕ) (θ : ℝ) {n : ℕ} (hn : 0 < n) (hnY : (n : ℝ) ≤ Y) :
    primePrescriptionExtension g Y P₀ θ n = g n := by
  rw [← fromPrimePowers_reconstruct g hg.2 hone hn]
  unfold primePrescriptionExtension fromPrimePowers Finsupp.prod
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p ∈ n.primeFactors := by simpa only [Nat.support_factorization] using hp
  have hpn : p ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp')
  have hpY : (p : ℝ) ≤ Y := (by exact_mod_cast hpn : (p : ℝ) ≤ n).trans hnY
  simp only [hpY, ↓reduceIte]

/-- Paper: prop:half-import (Proposition E.16), the original or the newly prescribed prime value is chosen literally. -/
theorem primePrescriptionExtension_prime (g : ℕ → ℂ) (Y : ℝ)
    (P₀ : Set ℕ) (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    primePrescriptionExtension g Y P₀ θ p =
      if (p : ℝ) ≤ Y then g p else ePhase (if p ∈ P₀ then θ else 0) := by
  simp only [primePrescriptionExtension, fromPrimePowers_prime _ hp, pow_one]

/-- Paper: prop:half-import (Proposition E.16), the prescription through 2X extends to the full required X². -/
theorem prefixPrimeValues_extension {g : ℕ → ℂ} {P₀ : Set ℕ} {A X θ : ℝ}
    (hprime : PrefixPrimeValues P₀ A X g θ) :
    PartialPrimeValues P₀ A X (primePrescriptionExtension g (2*X) P₀ θ) θ := by
  intro p hp hlo hhi
  rw [primePrescriptionExtension_prime g (2*X) P₀ θ hp]
  by_cases hpX : (p : ℝ) ≤ 2*X
  · simp only [hpX, ↓reduceIte]
    exact hprime p hp hlo hpX
  · simp only [hpX, ↓reduceIte]

/-- Paper: prop:half-import (Proposition E.16), preservation also includes every nonpositive zero-extended site. -/
theorem extend_prime_prescription_extension {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) (hone : g 1 = 1)
    (Y : ℝ) (P₀ : Set ℕ) (θ : ℝ) (m : ℤ) (hmY : (m : ℝ) ≤ Y) :
    extendByZero (primePrescriptionExtension g Y P₀ θ) m = extendByZero g m := by
  by_cases hm : 0 < m
  · simp only [extendByZero, hm, ↓reduceIte]
    apply primePrescriptionExtension_eq hg hone Y P₀ θ (Int.pos_iff_toNat_pos.mp hm)
    have hmcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hm)
    rwa [hmcast]
  · simp only [extendByZero, hm, ↓reduceIte]

/-- Paper: prop:half-import (Proposition E.16), the shifted progression prefix uses no modified value. -/
theorem prefixSum_primePrescriptionExtension {g : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) (hone : g 1 = 1)
    (P₀ : Set ℕ) (θ X : ℝ) (hX : 0 ≤ X) (g₂ : ℕ → ℂ)
    (h₁ h₂ r : ℤ) (ℓ : ℕ) (hh₁ : |(h₁ : ℝ)| ≤ X) :
    progressionCorrelationSum (primePrescriptionExtension g (2*X) P₀ θ) g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊ =
      progressionCorrelationSum g g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊ := by
  apply Finset.sum_congr rfl
  intro n hn
  have hnX : (n : ℝ) ≤ X :=
    (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2 :
      (n : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX)
  rw [extend_prime_prescription_extension hg hone (2*X) P₀ θ ((n : ℤ)+h₁) (by
    push_cast
    linarith [(abs_le.mp hh₁).2])]

/-- Paper: prop:half-import (Proposition E.16), a prefix estimate transfers without assuming g(1)=1. -/
theorem prefixBound_of_primeExtension {g g₂ : ℕ → ℂ}
    (hg : PositiveBoundedMultiplicative g) {P₀ : Set ℕ} {A X θ E : ℝ}
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hprime : PrefixPrimeValues P₀ A X g θ)
    (h₁ h₂ r : ℤ) (ℓ : ℕ) (hh₁ : |(h₁ : ℝ)| ≤ X)
    (hbound : ∀ f : ℕ → ℂ, PositiveBoundedMultiplicative f →
      PartialPrimeValues P₀ A X f θ →
      (ℓ : ℝ)/X * ‖progressionCorrelationSum f g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤ E) :
    (ℓ : ℝ)/X * ‖progressionCorrelationSum g g₂ h₁ h₂ r ℓ 0 ⌊X⌋₊‖ ≤ E := by
  rcases positiveMultiplicative_one_cases hg with hz | hone
  · rw [progressionSum_zero_left g₂ (fun n hn => positiveMultiplicative_zero hg hz hn),
      norm_zero, mul_zero]
    exact hE
  · have hh := hbound (primePrescriptionExtension g (2*X) P₀ θ)
      (primePrescriptionExtension_positiveBounded hg (2*X) P₀ θ)
      (prefixPrimeValues_extension hprime)
    rwa [prefixSum_primePrescriptionExtension hg hone P₀ θ X hX g₂ h₁ h₂ r ℓ hh₁] at hh

#print axioms primePrescriptionExtension_positiveBounded
#print axioms primePrescriptionExtension_eq
#print axioms primePrescriptionExtension_prime
#print axioms prefixPrimeValues_extension
#print axioms extend_prime_prescription_extension
#print axioms prefixSum_primePrescriptionExtension
#print axioms prefixBound_of_primeExtension
end LambertDigits.Correlation.Construction
