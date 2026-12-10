/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FiniteExpectations
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.LocalExpansion
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.ShortIntervals.MRTMultiplicativeReduction

/-! # Local unit completion with separate draws for each factor
-/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable def completionLocal (g : ℕ → ℂ) (P : Finset ℕ)
    (ω : P → Bool) (p k : ℕ) : ℂ :=
  if hp : p ∈ P then unitCoin (g p) (ω ⟨p, hp⟩) ^ k else g (p ^ k)

noncomputable def randomCompletion (g : ℕ → ℂ) (P : Finset ℕ)
    (ω : P → Bool) : ℕ → ℂ := fromPrimePowers (completionLocal g P ω)

noncomputable def completionLaw (g : ℕ → ℂ) (P : Finset ℕ)
    (hg : ∀ p ∈ P, ‖g p‖ ≤ 1) : FiniteLaw (P → Bool) :=
  FiniteLaw.independent (fun p : P => unitCoinLaw (g p) (hg p p.property))

@[simp] theorem completionLocal_zero (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (P : Finset ℕ) (ω : P → Bool) (p : ℕ) : completionLocal g P ω p 0 = 1 := by
  unfold completionLocal
  split_ifs <;> simp [hg1]

theorem randomCompletion_multiplicative (g : ℕ → ℂ) (P : Finset ℕ)
    (ω : P → Bool) : Multiplicative (randomCompletion g P ω) :=
  fromPrimePowers_multiplicative _

@[simp] theorem randomCompletion_one (g : ℕ → ℂ) (P : Finset ℕ)
    (ω : P → Bool) : randomCompletion g P ω 1 = 1 := by
  exact fromPrimePowers_one _

theorem randomCompletion_oneBounded (g : ℕ → ℂ) (hg : OneBounded g)
    (P : Finset ℕ) (ω : P → Bool) : OneBounded (randomCompletion g P ω) := by
  apply fromPrimePowers_oneBounded
  intro p k hp hk
  unfold completionLocal
  split_ifs
  · simp only [norm_pow, norm_unitCoin, one_pow, le_refl]
  · exact hg _ (pow_pos hp.pos k)

theorem randomCompletion_norm_le_one (g : ℕ → ℂ) (hg : OneBounded g)
    (P : Finset ℕ) (ω : P → Bool) (n : ℕ) : ‖randomCompletion g P ω n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [randomCompletion, fromPrimePowers]
  · exact randomCompletion_oneBounded g hg P ω n (Nat.pos_of_ne_zero hn)

/-- The original prime values outside the supply are unchanged. -/
theorem randomCompletion_prime_outside (g : ℕ → ℂ) (P : Finset ℕ)
    (ω : P → Bool) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) :
    randomCompletion g P ω p = g p := by
  simp [randomCompletion, fromPrimePowers_prime _ hp, completionLocal, hpP]

/-- On the supply, the local power rule holds with a unit value. -/
theorem randomCompletion_prime_power (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (P : Finset ℕ) (ω : P → Bool) {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (k : ℕ) :
    randomCompletion g P ω (p ^ k) = unitCoin (g p) (ω ⟨p, hpP⟩) ^ k := by
  rw [randomCompletion, fromPrimePowers_prime_pow _ (completionLocal_zero g hg1 P ω) hp]
  simp [completionLocal, hpP]

noncomputable def outsidePrimeProduct (g : ℕ → ℂ) (P : Finset ℕ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors \ P, g (p ^ n.factorization p)

/-- Only the finite supply is randomized when taking the expectation. -/
theorem randomCompletion_split (g : ℕ → ℂ) (hg1 : g 1 = 1)
    (P : Finset ℕ) (ω : P → Bool) (n : ℕ) :
    randomCompletion g P ω n =
      (∏ p : P, unitCoin (g p) (ω p) ^ n.factorization p) * outsidePrimeProduct g P n := by
  rw [randomCompletion, fromPrimePowers_split _ P (completionLocal_zero g hg1 P ω)]
  congr 1
  · rw [← prod_coe_sort P (fun p => completionLocal g P ω p (n.factorization p))]
    apply Finset.prod_congr rfl
    intro p _
    simp [completionLocal, p.property]
  · unfold outsidePrimeProduct
    apply Finset.prod_congr rfl
    intro p hp
    simp [completionLocal, (mem_sdiff.mp hp).2]

/-- First moment outside the squares of supply primes. The hypothesis
on exponents separates the finite algebra from divisibility. -/
theorem randomCompletion_average_of_exponents_le_one (g : ℕ → ℂ)
    (hgm : Multiplicative g) (hg1 : g 1 = 1) (P : Finset ℕ)
    (hg : ∀ p ∈ P, ‖g p‖ ≤ 1) {n : ℕ} (hn : 0 < n)
    (hsquarefree : ∀ p ∈ P, n.factorization p ≤ 1) :
    complexAverage (completionLaw g P hg) (fun ω => randomCompletion g P ω n) = g n := by
  simp_rw [randomCompletion_split g hg1 P]
  rw [complexAverage_mul_const]
  unfold completionLaw
  rw [complexAverage_independent_product
    (fun p : P => unitCoinLaw (g p) (hg p p.property))
    (fun (p : P) (b : Bool) => unitCoin (g p) b ^ n.factorization p)]
  have hmoment (p : P) :
      complexAverage (unitCoinLaw (g p) (hg p p.property))
        (fun b => unitCoin (g p) b ^ n.factorization p) = g ((p : ℕ) ^ n.factorization p) := by
    have hk := hsquarefree p p.property
    interval_cases he : n.factorization p
    · simp [he, hg1]
    · simp [he]
  simp_rw [hmoment]
  rw [prod_coe_sort P (fun p => g (p ^ n.factorization p))]
  rw [← fromPrimePowers_reconstruct g hgm hg1 hn]
  exact (fromPrimePowers_split (fun p k => g (p ^ k)) P
    (by intro p; simp [hg1]) n).symm

/-- For prime numbers, the exponent lemma gives exactly the stated
exceptional set of prime-square multiples. -/
theorem randomCompletion_average (g : ℕ → ℂ)
    (hgm : Multiplicative g) (hg1 : g 1 = 1) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, ‖g p‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hsquarefree : ∀ p ∈ P, ¬p ^ 2 ∣ n) :
    complexAverage (completionLaw g P hg) (fun ω => randomCompletion g P ω n) = g n := by
  apply randomCompletion_average_of_exponents_le_one g hgm hg1 P hg hn
  intro p hp
  have hnot := hsquarefree p hp
  rw [(hP p hp).pow_dvd_iff_le_factorization hn.ne'] at hnot
  omega

/-- The draw for the second factor is independent, even when both
arguments contain the same supply prime. -/
theorem independent_randomCompletion_product (f g : ℕ → ℂ)
    (hfm : Multiplicative f) (hgm : Multiplicative g) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hf : ∀ p ∈ P, ‖f p‖ ≤ 1) (hg : ∀ p ∈ P, ‖g p‖ ≤ 1)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnfree : ∀ p ∈ P, ¬p ^ 2 ∣ n) (hmfree : ∀ p ∈ P, ¬p ^ 2 ∣ m) :
    complexAverage ((completionLaw f P hf).product (completionLaw g P hg))
      (fun ω => randomCompletion f P ω.1 n * randomCompletion g P ω.2 m) = f n * g m := by
  rw [complexAverage_independent_pair (completionLaw f P hf) (completionLaw g P hg)
    (fun ω => randomCompletion f P ω n) (fun ω => randomCompletion g P ω m),
    randomCompletion_average f hfm hf1 P hP hf hn hnfree,
    randomCompletion_average g hgm hg1 P hP hg hm hmfree]

end LambertDigits.Correlation.Construction
