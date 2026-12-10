import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Examples

/-! # The completely additive companion

Algebraic preparation for the Lambert bridge in Proposition. The companion is
defined from the prime factorization, agrees with the original function at primes,
and is completely additive without any additivity assumption on the original function.
-/

open Finset ArithmeticFunction

namespace LambertDigits.Averages

/-- The completely additive companion `f*(n) = ∑_{p^k∥n} k f(p)`.
-/
noncomputable def additiveCompanion (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  n.factorization.sum fun p k => (k : ℤ) * f p

/-- The companion written explicitly over the finite set of prime divisors. -/
theorem additiveCompanion_eq_sum_primeFactors (f : ℕ → ℤ) (n : ℕ) :
    additiveCompanion f n = ∑ p ∈ n.primeFactors, (n.factorization p : ℤ) * f p := rfl

/-- Every companion is completely additive on positive arguments.
-/
theorem additiveCompanion_isCompletelyAdditive (f : ℕ → ℤ) :
    IsCompletelyAdditive (additiveCompanion f) := by
  intro m n hm hn
  simp only [additiveCompanion, Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

/-- The companion and original function agree at every prime.
-/
theorem additiveCompanion_apply_prime (f : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    additiveCompanion f p = f p := by
  simp [additiveCompanion, hp.factorization]

/-- The companion of a completely additive function agrees with it on positive integers. -/
theorem IsCompletelyAdditive.additiveCompanion_eq {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) {n : ℕ} (hn : n ≠ 0) :
    additiveCompanion f n = f n :=
  (hf.eq_sum_primeFactors hn).symm

/-- The companion preserves the prime bound from the prime-power growth hypothesis. -/
theorem additiveCompanion_primeBound {f : ℕ → ℤ} {M : ℝ} (hM : PrimePowerBound f M) :
    PrimeBound (additiveCompanion f) M := by
  intro p hp
  rw [additiveCompanion_apply_prime f hp]
  simpa using hM p 1 hp le_rfl

/-- The companion satisfies the same prime-power growth bound as the original function. -/
theorem additiveCompanion_primePowerBound {f : ℕ → ℤ} {M : ℝ}
    (hM : PrimePowerBound f M) : PrimePowerBound (additiveCompanion f) M :=
  IsCompletelyAdditive.primePowerBound (additiveCompanion_isCompletelyAdditive f)
    (additiveCompanion_primeBound hM)

/-- Passing to the companion leaves the active-prime reciprocal sequence unchanged. -/
theorem activePrimeReciprocals_additiveCompanion (f : ℕ → ℤ) :
    activePrimeReciprocals (additiveCompanion f) = activePrimeReciprocals f := by
  unfold activePrimeReciprocals
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hne⟩
    exact ⟨hp, by simpa [additiveCompanion_apply_prime f hp] using hne⟩
  · rintro ⟨hp, hne⟩
    exact ⟨hp, by simpa [additiveCompanion_apply_prime f hp] using hne⟩

/-- Divergence is preserved exactly by the companion.
-/
theorem hasDivergentActivePrimes_additiveCompanion_iff (f : ℕ → ℤ) :
    HasDivergentActivePrimes (additiveCompanion f) ↔ HasDivergentActivePrimes f := by
  unfold HasDivergentActivePrimes
  rw [activePrimeReciprocals_additiveCompanion]

/-- The integer coefficient of the prime-power correction in Proposition.
-/
def primePowerCorrection (f : ℕ → ℤ) (p k : ℕ) : ℤ :=
  f p - (f (p ^ k) - f (p ^ (k - 1)))

/-- The correction coefficients have the paper's bound `|c_{p,k}| ≤ 2 M k`. -/
theorem abs_primePowerCorrection_le {f : ℕ → ℤ} {M : ℝ}
    (hM : PrimePowerBound f M) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    |(primePowerCorrection f p k : ℝ)| ≤ 2 * M * k := by
  have hp1 : |(f p : ℝ)| ≤ M := by simpa using hM p 1 hp le_rfl
  have hpk := hM p k hp (by omega)
  have hpk1 := hM p (k - 1) hp (by omega)
  have hkcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have habs : |(primePowerCorrection f p k : ℝ)| ≤
      |(f p : ℝ)| + (|(f (p ^ k) : ℝ)| + |(f (p ^ (k - 1)) : ℝ)|) := by
    simp only [primePowerCorrection, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
  rw [hkcast] at hpk1
  nlinarith

/-- Telescoping the prime-power corrections recovers the companion error on a prime power. -/
theorem sum_primePowerCorrection {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    (p m : ℕ) :
    ∑ k ∈ Icc 2 m, primePowerCorrection f p k = (m : ℤ) * f p - f (p ^ m) := by
  induction m with
  | zero => simp [hf.map_one]
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      simp only [primePowerCorrection, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- Additivity on a finite family of pairwise coprime positive factors.
-/
theorem IsArithmeticAdditive.map_prod {f : ℕ → ℤ} (hf : IsArithmeticAdditive f)
    {ι : Type*} (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, g i ≠ 0)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (g i).Coprime (g j)) :
    f (∏ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.map_one]
  | @insert a s ha ih =>
    have ha0 := hg a (mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (mem_insert_of_mem hi)
    have hsCop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (g i).Coprime (g j) :=
      fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have haCop : (g a).Coprime (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (mem_insert_self a s) i (mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    rw [prod_insert ha, sum_insert ha, hf ha0 (prod_ne_zero_iff.mpr hs0) haCop,
      ih hs0 hsCop]

/-- Expansion of an additive function over its prime-power factors.
-/
theorem IsArithmeticAdditive.eq_sum_primePowers {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  calc f n = f (∏ p ∈ n.primeFactors, p ^ n.factorization p) := by
        rw [← Nat.prod_primeFactors_pow_factorization hn]
    _ = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
        apply hf.map_prod
        · exact fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
        · intro p hp q hq hpq
          exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq) hpq

/-- Exact finite correction identity before summation into a Lambert series.
-/
theorem additiveCompanion_sub_eq_sum_corrections {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {n : ℕ} (hn : n ≠ 0) :
    additiveCompanion f n - f n =
      ∑ p ∈ n.primeFactors, ∑ k ∈ Icc 2 (n.factorization p), primePowerCorrection f p k := by
  rw [additiveCompanion_eq_sum_primeFactors, hf.eq_sum_primePowers hn, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  exact (sum_primePowerCorrection hf p (n.factorization p)).symm

end LambertDigits.Averages
