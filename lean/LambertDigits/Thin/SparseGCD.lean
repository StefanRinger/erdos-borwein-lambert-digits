import LambertDigits.Thin.SparseRoughness

/-!
# The exact gcd decomposition for the conditional third event

The small-prime product is squarefree. At a small prime, multiplying M
by that product increases the possible gcd exponent by exactly one if
and only if the valuation of a exceeds the valuation of M.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The valuation of a product of distinct primes is the indicator
of the finite prime set. -/
theorem factorization_prod_distinct_primes (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (p : ℕ) :
    (∏ q ∈ s, q).factorization p = if p ∈ s then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => (hs q hq).ne_zero)]
  calc
    _ = ∑ q ∈ s, if q = p then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [(hs q hq).factorization]
      simp only [Finsupp.single_apply]
    _ = _ := by simp

theorem smallPrimeProduct_factorization (z p : ℕ) :
    (smallPrimeProduct z).factorization p = if p ∈ smallPrimes z then 1 else 0 :=
  factorization_prod_distinct_primes (smallPrimes z)
    (fun _ hp => (mem_smallPrimes.mp hp).1) p

/-- The ε set of small primes with an additional gcd level. -/
def excessSmallPrimes (a M z : ℕ) : Finset ℕ :=
  (smallPrimes z).filter fun p => M.factorization p < a.factorization p

def excessSmallPrimeProduct (a M z : ℕ) : ℕ := ∏ p ∈ excessSmallPrimes a M z, p

theorem excessSmallPrimeProduct_pos (a M z : ℕ) : 0 < excessSmallPrimeProduct a M z := by
  apply prod_pos
  intro p hp
  exact (mem_smallPrimes.mp (mem_filter.mp hp).1).1.pos

theorem excessSmallPrimeProduct_factorization (a M z p : ℕ) :
    (excessSmallPrimeProduct a M z).factorization p =
      if p ∈ smallPrimes z ∧ M.factorization p < a.factorization p then 1 else 0 := by
  simpa only [excessSmallPrimeProduct, excessSmallPrimes, mem_filter] using
    factorization_prod_distinct_primes (excessSmallPrimes a M z)
      (fun _ hp => (mem_smallPrimes.mp (mem_filter.mp hp).1).1) p

/-- The full identity g₂ = g_M · ε from part (c1). -/
theorem gcd_mul_smallPrimeProduct {a M : ℕ} (ha : 0 < a) (hM : 0 < M) (z : ℕ) :
    Nat.gcd a (M * smallPrimeProduct z) =
      Nat.gcd a M * excessSmallPrimeProduct a M z := by
  have hP := smallPrimeProduct_pos z
  have hE := excessSmallPrimeProduct_pos a M z
  have hg := Nat.gcd_pos_of_pos_left M ha
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left (M * smallPrimeProduct z) ha).ne'
    (mul_pos hg hE).ne'
  intro p
  rw [Nat.factorization_gcd ha.ne' (mul_pos hM hP).ne',
    Nat.factorization_mul hM.ne' hP.ne',
    Nat.factorization_mul hg.ne' hE.ne', Nat.factorization_gcd ha.ne' hM.ne',
    Finsupp.add_apply, Finsupp.inf_apply, Finsupp.inf_apply, Finsupp.add_apply,
    smallPrimeProduct_factorization, excessSmallPrimeProduct_factorization]
  by_cases hp : p ∈ smallPrimes z <;>
    by_cases hcmp : M.factorization p < a.factorization p <;> simp [hp, hcmp] <;> omega

/-- The literal product form of the gcd identity for direct substitution in (c1). -/
theorem gcd_mul_smallPrimeProduct_eq_prod {a M : ℕ} (ha : 0 < a) (hM : 0 < M) (z : ℕ) :
    Nat.gcd a (M * smallPrimeProduct z) = Nat.gcd a M *
      ∏ p ∈ (smallPrimes z).filter (fun p => M.factorization p < a.factorization p), p :=
  gcd_mul_smallPrimeProduct ha hM z

/-- Precisely the valuation condition behind the roughness constraint in part (c2). -/
theorem isZRough_div_gcd_iff_factorization_le {a M : ℕ}
    (ha : 0 < a) (hM : 0 < M) (z : ℕ) :
    IsZRough z (a / Nat.gcd a M) ↔
      ∀ p ∈ smallPrimes z, a.factorization p ≤ M.factorization p := by
  rw [isZRough_iff_no_small_prime_divisor]
  have hfac (p : ℕ) : (a / Nat.gcd a M).factorization p =
      a.factorization p - min (a.factorization p) (M.factorization p) := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left a M), Nat.factorization_gcd ha.ne' hM.ne',
      Finsupp.tsub_apply, Finsupp.inf_apply]
  have hquot : a / Nat.gcd a M ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a M))
      (Nat.gcd_pos_of_pos_left M ha)).ne'
  constructor
  · intro h p hp
    have hz := Nat.factorization_eq_zero_of_not_dvd (h p hp)
    rw [hfac] at hz
    omega
  · intro h p hp hpa
    have hpos := (mem_smallPrimes.mp hp).1.factorization_pos_of_dvd hquot hpa
    rw [hfac] at hpos
    have hle := h p hp
    omega

/-- The rough quotient introduces no additional small-prime levels. -/
theorem gcd_mul_smallPrimeProduct_of_rough {a M : ℕ} (ha : 0 < a) (hM : 0 < M)
    {z : ℕ} (hrough : IsZRough z (a / Nat.gcd a M)) :
    Nat.gcd a (M * smallPrimeProduct z) = Nat.gcd a M := by
  have hfac := (isZRough_div_gcd_iff_factorization_le ha hM z).mp hrough
  have he : excessSmallPrimes a M z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (not_lt_of_ge (hfac p (mem_filter.mp hp).1)) (mem_filter.mp hp).2
  rw [gcd_mul_smallPrimeProduct ha hM z]
  simp only [excessSmallPrimeProduct, he, prod_empty, mul_one]

#print axioms gcd_mul_smallPrimeProduct
#print axioms isZRough_div_gcd_iff_factorization_le
#print axioms gcd_mul_smallPrimeProduct_of_rough

end LambertDigits.Thin
