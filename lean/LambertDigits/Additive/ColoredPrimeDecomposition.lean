import LambertDigits.Additive.ColoredPoissonBudget
import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Arithmetic.Model.PrimeDecomposition

/-! # Exact weighted prime-factor identities for the actual source

The inactive primes are removed only because their true weight is zero.
No unweighted omega identity is substituted for a general additive function.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Additive.Model
open scoped Classical BigOperators

namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a squarefree
integer carries the sum of the actual prime values of an additive function. -/
theorem additiveSquarefreePrimeSum {f : ℕ → ℕ} (hf : additive f)
    {n : ℕ} (hn : Squarefree n) : f n = ∑ p ∈ n.primeFactors, f p := by
  rw [additive.eq_sum_primePowers hf hn.ne_zero]
  apply sum_congr rfl
  intro p hp
  have he := Nat.factorization_eq_one_of_squarefree hn
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  rw [he, pow_one]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), prime-preserving
truncation retains the original weights on every squarefree rough quotient. -/
theorem primePreservingSquarefreeSum {f w : ℕ → ℕ} (hf : additive f)
    (hprime : ∀ p : ℕ, p.Prime → f p = w p) {n : ℕ} (hn : Squarefree n) :
    f n = ∑ p ∈ n.primeFactors, w p := by
  rw [additiveSquarefreePrimeSum hf hn]
  exact sum_congr rfl (fun p hp => hprime p (Nat.prime_of_mem_primeFactors hp))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
gcd quotient has precisely the prime factors above the saturated cutoff. -/
theorem gcdQuotientPrimeFactors {Q M cutoff : ℕ}
    (hQ : Q ≠ 0) (hM : M ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ cutoff →
      M.factorization p ≤ Q.factorization p) :
    (M / Nat.gcd Q M).primeFactors = M.primeFactors.filter (fun p => cutoff < p) := by
  let A := Nat.gcd Q M
  let q := M / A
  have hAM : A ∣ M := Nat.gcd_dvd_right Q M
  have hprod : A * q = M := Nat.mul_div_cancel' hAM
  have hq : q ≠ 0 := by
    intro h
    exact hM (by rw [← hprod, h, mul_zero])
  have hfac (p : ℕ) : q.factorization p =
      M.factorization p - min (Q.factorization p) (M.factorization p) := by
    change (M / Nat.gcd Q M).factorization p = _
    rw [Nat.factorization_div (Nat.gcd_dvd_right Q M), Finsupp.tsub_apply,
      Nat.factorization_gcd hQ hM, Finsupp.inf_apply]
  ext p
  constructor
  · intro hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
    refine mem_filter.mpr ⟨hprime.mem_primeFactors
      (hpdq.trans (Nat.div_dvd_of_dvd hAM)) hM, ?_⟩
    by_contra hn
    have hzero : q.factorization p = 0 := by
      rw [hfac, min_eq_right (hcap p hprime (le_of_not_gt hn)), Nat.sub_self]
    have hpos := hprime.factorization_pos_of_dvd hq hpdq
    omega
  · intro hp
    obtain ⟨hpM, hpbig⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpM
    have hpMdiv := Nat.dvd_of_mem_primeFactors hpM
    have hpnotA : ¬ p ∣ A := by
      intro hpA
      exact (not_le_of_gt hpbig) (honly p hprime
        (hpA.trans (Nat.gcd_dvd_left Q M)))
    have hpq : p ∣ q := by
      have h := hprime.dvd_mul.mp (show p ∣ A * q by simpa only [hprod] using hpMdiv)
      exact h.resolve_left hpnotA
    exact hprime.mem_primeFactors hpq hq

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the genuine
arithmetic colour sum is the weighted sum over the actual dividing primes. -/
theorem weightedPrimeCountsEqSum (w : ℕ → ℕ) (T primes : Finset ℕ)
    (n : ℕ) (t : Offset T) :
    weightedPrimeCounts w T primes n t =
      ∑ p ∈ primes.filter (fun p => p ∣ n + t.val), w p := by
  unfold weightedPrimeCounts primePatterns
  simp_rw [mul_ite, mul_one, mul_zero]
  calc
    _ = ∑ p ∈ primes, if p ∣ n + t.val then w p else 0 :=
      Finset.sum_coe_sort primes (fun p => if p ∣ n + t.val then w p else 0)
    _ = _ := (Finset.sum_filter _ _).symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
rough weighted sum splits into the actual active window and the literal tail. -/
theorem weightedPrimeWindowSplit (w : ℕ → ℕ) (T primes : Finset ℕ)
    (n : ℕ) (t : Offset T) {cutoff : ℕ} {upper : ℝ}
    (hnt : n + t.val ≠ 0) (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧
      (p : ℝ) ≤ upper ∧ w p ≠ 0) :
    (∑ p ∈ (n + t.val).primeFactors.filter (fun p => cutoff < p), w p) =
      weightedPrimeCounts w T primes n t + weightedLargePrimeCount w upper n t.val := by
  let rough := (n + t.val).primeFactors.filter (fun p => cutoff < p)
  let low := rough.filter (fun p : ℕ => (p : ℝ) ≤ upper)
  have hlow : low.filter (fun p => w p ≠ 0) =
      primes.filter (fun p => p ∣ n + t.val) := by
    ext p
    simp only [low, rough, mem_filter, Nat.mem_primeFactors, hwindow, hnt, and_true]
    aesop
  have hhigh : rough.filter (fun p : ℕ => ¬ (p : ℝ) ≤ upper) =
      (n + t.val).primeFactors.filter (fun p : ℕ => upper < (p : ℝ)) := by
    ext p
    simp only [rough, mem_filter, not_le]
    constructor
    · rintro ⟨⟨hp, _⟩, hpu⟩
      exact ⟨hp, hpu⟩
    · rintro ⟨hp, hpu⟩
      have hcut : cutoff < p := by exact_mod_cast hupper.trans_lt hpu
      exact ⟨⟨hp, hcut⟩, hpu⟩
  have hlowSum : (∑ p ∈ low, w p) =
      ∑ p ∈ primes.filter (fun p => p ∣ n + t.val), w p := by
    rw [← Finset.sum_filter_ne_zero low, hlow]
  have hsplit := Finset.sum_filter_add_sum_filter_not rough
    (fun p : ℕ => (p : ℝ) ≤ upper) w
  rw [hhigh] at hsplit
  rw [weightedPrimeCountsEqSum, weightedLargePrimeCount]
  exact hsplit.symm.trans (congrArg
    (fun x => x + ∑ p ∈ (n + t.val).primeFactors.filter
      (fun p : ℕ => upper < (p : ℝ)), w p) hlowSum)

end LambertDigits.Additive
