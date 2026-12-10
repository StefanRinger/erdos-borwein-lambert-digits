import LambertDigits.Arithmetic.Model.ModelPrimeExclusivity

/-!
# The actual squarefree atom products

Atom coordinate d_t is the product of
the selected primes dividing n+t. It is always squarefree; nothing
is assumed about squarefreeness of n+t itself. With short offset
diameter, distinct coordinates have disjoint prime fibers and thus
coprime atom products.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.ModelImport

/-- The squarefree product actually selected by n at shift t. -/
def primeProduct (P : Finset ℕ) (n t : ℕ) : ℕ := ∏ p ∈ primeFiber P n t, p

theorem prime_fiber_prime (P : Finset ℕ) (n t : ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ primeFiber P n t) : p.Prime :=
  hP p ((mem_prime_fiber_iff P n t p).mp hp).1

/-- A product over a finite set of primes is squarefree. -/
theorem product_from_primes_squarefree (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  · intro p hp
    exact (hP p hp).squarefree

theorem prime_product_pos (P : Finset ℕ) (n t : ℕ)
    (hP : ∀ p ∈ P, p.Prime) : 0 < primeProduct P n t := by
  apply prod_pos
  intro p hp
  exact (prime_fiber_prime P n t hP hp).pos

theorem prime_product_squarefree (P : Finset ℕ) (n t : ℕ)
    (hP : ∀ p ∈ P, p.Prime) : Squarefree (primeProduct P n t) :=
  product_from_primes_squarefree _ (fun _ hp => prime_fiber_prime P n t hP hp)

/-- The prime factor set of an atom product is exactly its selected fiber. -/
theorem prime_product_prime_factors (P : Finset ℕ) (n t : ℕ)
    (hP : ∀ p ∈ P, p.Prime) : (primeProduct P n t).primeFactors = primeFiber P n t :=
  Nat.primeFactors_prod (fun _ hp => prime_fiber_prime P n t hP hp)

/-- The selected product divides the actual number, even when that number is zero. -/
theorem prime_product_dvd (P : Finset ℕ) (n t : ℕ)
    (hP : ∀ p ∈ P, p.Prime) : primeProduct P n t ∣ n + t := by
  by_cases hzero : n + t = 0
  · rw [hzero]
    exact dvd_zero _
  · have hsub : primeFiber P n t ⊆ (n + t).primeFactors := by
      intro p hp
      have hh := (mem_prime_fiber_iff P n t p).mp hp
      exact Nat.mem_primeFactors.mpr ⟨hP p hh.1, hh.2, hzero⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
      (Nat.prod_primeFactors_dvd (n + t))

/-- Each atom coordinate is coprime to the initial modulus whenever
all selected primes are coprime to it. -/
theorem prime_product_coprime_modulus (P : Finset ℕ) (n t Q : ℕ)
    (hP : ∀ p ∈ P, p.Coprime Q) : (primeProduct P n t).Coprime Q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact hP p ((mem_prime_fiber_iff P n t p).mp hp).1

/-- Atom products of distinct shifts are pairwise coprime. -/
theorem prime_product_coprime (T P : Finset ℕ) (n : ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ))
    {t u : ℕ} (ht : t ∈ T) (hu : u ∈ T) (htu : t ≠ u) :
    (primeProduct P n t).Coprime (primeProduct P n u) := by
  have hdis := prime_fiber_disjoint T P n hdiam ht hu htu
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply (Nat.coprime_primes (prime_fiber_prime P n t hP hp)
    (prime_fiber_prime P n u hP hq)).mpr
  intro hpq
  subst q
  exact disjoint_left.mp hdis hp hq

theorem prime_product_pairwise (T P : Finset ℕ) (n : ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    Pairwise (fun t u : Offset T => (primeProduct P n t.val).Coprime
      (primeProduct P n u.val)) := by
  intro t u htu
  apply prime_product_coprime T P n hP hdiam t.property u.property
  intro h
  exact htu (Subtype.ext h)

/-- The count coordinate is exactly ω of the selected atom product. -/
theorem prime_product_omega_eq_count (T P : Finset ℕ) (n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : Offset T) :
    omega (primeProduct P n t.val) = count T P n t := by
  rw [array_omega_eq_card, prime_product_prime_factors P n t.val hP]
  rfl

/-- By squarefreeness, the same identity also holds with Ω. -/
theorem prime_product_card_factors_eq_count (T P : Finset ℕ) (n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : Offset T) :
    ArithmeticFunction.cardFactors (primeProduct P n t.val) = count T P n t := by
  have he := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    (prime_product_pos P n t.val hP).ne').mpr (prime_product_squarefree P n t.val hP)
  exact he.symm.trans (prime_product_omega_eq_count T P n hP t)

def combinedPrimeFiber (T P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  T.biUnion (fun t => primeFiber P n t)

theorem mem_combined_prime_fiber_iff (T P : Finset ℕ) (n p : ℕ) :
    p ∈ combinedPrimeFiber T P n ↔ p ∈ P ∧ ∃ t ∈ T, p ∣ n + t := by
  simp only [combinedPrimeFiber, mem_biUnion, mem_prime_fiber_iff]
  constructor
  · rintro ⟨t, ht, hp, hd⟩
    exact ⟨hp, t, ht, hd⟩
  · rintro ⟨hp, t, ht, hd⟩
    exact ⟨t, ht, hp, hd⟩

/-- The total product D_c contains each hit prime factor exactly once. -/
theorem prime_product_assembly_eq (T P : Finset ℕ) (n : ℕ)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    (∏ t ∈ T, primeProduct P n t) = ∏ p ∈ combinedPrimeFiber T P n, p := by
  symm
  apply prod_biUnion
  intro t ht u hu htu
  exact prime_fiber_disjoint T P n hdiam ht hu htu

theorem prime_product_assembly_squarefree (T P : Finset ℕ) (n : ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    Squarefree (∏ t ∈ T, primeProduct P n t) := by
  rw [prime_product_assembly_eq T P n hdiam]
  apply product_from_primes_squarefree
  intro p hp
  exact hP p ((mem_combined_prime_fiber_iff T P n p).mp hp).1

#print axioms prime_product_squarefree
#print axioms prime_product_pairwise
#print axioms prime_product_card_factors_eq_count
#print axioms prime_product_assembly_eq

end LambertDigits.Arithmetic.Model.ModelImport
