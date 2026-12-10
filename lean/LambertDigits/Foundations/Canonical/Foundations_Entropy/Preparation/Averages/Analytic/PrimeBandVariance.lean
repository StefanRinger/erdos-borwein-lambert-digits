import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.MertensBounds
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeDivisorVariance
import Mathlib.Data.Nat.Factorization.Basic

/-! # Variance of the intermediate prime band

The first part of Proposition uses only elementary cardinality and the
absolute Mertens error. In particular, no prime-counting estimate is needed:
there are at most `sqrt J` positive integers below `sqrt J`, and the finite CRT
variance bound already absorbs their rounding errors into an absolute constant.
-/

open Finset Real

namespace LambertDigits.Averages

/-- A finite set of positive integers below `sqrt J` has squared cardinality at
most `J` (the elementary counting step in Proposition, Part 1).
-/
theorem card_sq_le_of_le_sqrt {P : Finset ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (hpos : ∀ p ∈ P, 1 ≤ p) (hbound : ∀ p ∈ P, (p : ℝ) ≤ sqrt J) :
    (P.card : ℝ) ^ 2 ≤ J := by
  have hsub : P ⊆ Icc 1 ⌊sqrt J⌋₊ := fun p hp =>
    mem_Icc.mpr ⟨hpos p hp, Nat.le_floor (hbound p hp)⟩
  have hcard : P.card ≤ ⌊sqrt J⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  have hcard' : (P.card : ℝ) ≤ sqrt J :=
    (by exact_mod_cast hcard : (P.card : ℝ) ≤ ⌊sqrt J⌋₊).trans
      (Nat.floor_le (sqrt_nonneg J))
  exact (pow_le_pow_left₀ (by positivity) hcard' 2).trans_eq (sq_sqrt hJ)

/-- The reciprocal mass of an arbitrary prime subset in `(y,x]` is bounded by
the full Mertens band mass (Proposition, Part 1).
-/
theorem sum_prime_reciprocal_le_mass_sub {P : Finset ℕ} {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) (hP : ∀ p ∈ P, p.Prime)
    (hlower : ∀ p ∈ P, y < p) (hupper : ∀ p ∈ P, (p : ℝ) ≤ x) :
    (∑ p ∈ P, (1 : ℝ) / p) ≤ primeReciprocalMass x - primeReciprocalMass y := by
  have hsub : P ⊆ (⌊x⌋₊).primesLE \ (⌊y⌋₊).primesLE := by
    intro p hp
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (hupper p hp), hP p hp⟩, ?_⟩
    intro hp'
    exact (Nat.not_le_of_lt ((Nat.floor_lt hy).mpr (hlower p hp)))
      (Nat.le_of_mem_primesLE hp')
  calc (∑ p ∈ P, (1 : ℝ) / p)
      ≤ ∑ p ∈ (⌊x⌋₊).primesLE \ (⌊y⌋₊).primesLE, (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    _ = primeReciprocalMass x - primeReciprocalMass y := by
        rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hyx))]
        simp only [primeReciprocalMass_eq_sum]

/-- The Mertens mass between `N^(1/u)` and any `x ≤ N` is at most `log u + 2C`.
The error constant is absolute and is fixed before `N` and `u`.
-/
theorem primeReciprocalMass_sub_rpow_le {C : ℝ}
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalMass x - log (log x)| ≤ C)
    {N u x : ℝ} (hN : 1 < N) (hu : 0 < u) (hx : 2 ≤ x) (hxN : x ≤ N)
    (hy : 2 ≤ N ^ (1 / u)) :
    primeReciprocalMass x - primeReciprocalMass (N ^ (1 / u)) ≤ log u + 2 * C := by
  have hNlog : 0 < log N := log_pos hN
  have hxlog : 0 < log x := log_pos (by linarith)
  have hlog : log (log (N ^ (1 / u))) = log (log N) - log u := by
    rw [log_rpow (by linarith : 0 < N), one_div_mul_eq_div, log_div hNlog.ne' hu.ne']
  have hmono : log (log x) ≤ log (log N) :=
    log_le_log hxlog (log_le_log (by linarith) hxN)
  have h := primeReciprocalMass_sub_le hC hy hx
  rw [hlog] at h
  linarith

/-- The intermediate prime band has variance `M² (log u + O(1))`, uniformly in
every progression shift. The sole constant `C` is the absolute Mertens error
(Proposition, Part 1).
-/
theorem variance_primeBand_le (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ)
    (P : Finset ℕ) (c : ℕ → ℝ) {M C N u : ℝ}
    (hM : 0 ≤ M)
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalMass x - log (log x)| ≤ C)
    (hN : 2 ≤ N) (hu : 0 < u) (hJ : (b : ℝ) - a ≤ 2 * N)
    (hy : 2 ≤ N ^ (1 / u)) (hyJ : N ^ (1 / u) ≤ sqrt ((b : ℝ) - a))
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, Nat.Coprime L p)
    (hc : ∀ p ∈ P, |c p| ≤ M)
    (hlower : ∀ p ∈ P, N ^ (1 / u) < p)
    (hupper : ∀ p ∈ P, (p : ℝ) ≤ sqrt ((b : ℝ) - a)) :
    (intervalSample a b hab).variance (fun k => primeDivisorSum P c ((L : ℤ) * k + s)) ≤
      M ^ 2 * (log u + 2 * C + 5) := by
  have hJ0 : (0 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast sub_nonneg.mpr hab.le
  have hcard := card_sq_le_of_le_sqrt hJ0 (fun p hp => (hP p hp).one_lt.le) hupper
  have hxN : sqrt ((b : ℝ) - a) ≤ N :=
    (sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hmass := sum_prime_reciprocal_le_mass_sub (by linarith : 0 ≤ N ^ (1 / u))
    hyJ hP hlower hupper
  have hband := primeReciprocalMass_sub_rpow_le hC (by linarith : 1 < N) hu
    (hy.trans hyJ) hxN hy
  refine (variance_primeDivisorSum_le_add_five a b hab L s P c hM hP hcop hc hcard).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
  linarith

/-- An integer below `x⁴` has at most three distinct prime divisors at least
`x`, for `x ≥ 1` (Proposition, Part 1).
-/
theorem card_large_prime_divisors_le_three (P : Finset ℕ) (n : ℕ) {x : ℝ}
    (hn : n ≠ 0) (hx : 1 ≤ x) (hsize : (n : ℝ) < x ^ 4)
    (hP : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ n)
    (hlower : ∀ p ∈ P, x ≤ p) : P.card ≤ 3 := by
  have hsub : P ⊆ n.primeFactors := fun p hp =>
    (hP p hp).mem_primeFactors (hdvd p hp) hn
  have hprod : (∏ p ∈ P, p) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    ((prod_dvd_prod_of_subset P n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n))
  have hprod' : (∏ p ∈ P, (p : ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod
  have hpow : x ^ P.card ≤ n := by
    have h : (∏ _p ∈ P, x) ≤ ∏ p ∈ P, (p : ℝ) :=
      prod_le_prod₀ (fun _ _ => by linarith : ∀ p ∈ P, 0 ≤ x) hlower
    simpa only [prod_const] using h.trans hprod'
  by_contra h
  have hcard : 4 ≤ P.card := by omega
  have h4 : x ^ 4 ≤ (n : ℝ) := (pow_le_pow_right₀ hx hcard).trans hpow
  exact (not_le_of_gt hsize) h4

/-- The contribution of primes at least `x` is bounded by `3M` for every nonzero
integer of size below `x⁴` (Proposition, Part 1).
-/
theorem abs_primeDivisorSum_le_three_mul (P : Finset ℕ) (c : ℕ → ℝ) (n : ℤ)
    {M x : ℝ} (hM : 0 ≤ M) (hn : n ≠ 0) (hx : 1 ≤ x)
    (hsize : (n.natAbs : ℝ) < x ^ 4)
    (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, |c p| ≤ M)
    (hlower : ∀ p ∈ P, x ≤ p) : |primeDivisorSum P c n| ≤ 3 * M := by
  let Q : Finset ℕ := P.filter fun (p : ℕ) => (p : ℤ) ∣ n
  have hQ : Q.card ≤ 3 := card_large_prime_divisors_le_three Q n.natAbs
    (Int.natAbs_ne_zero.mpr hn) hx hsize
    (fun p hp => hP p (mem_filter.mp hp).1)
    (fun p hp => Int.natCast_dvd.mp (mem_filter.mp hp).2)
    (fun p hp => hlower p (mem_filter.mp hp).1)
  have heq : primeDivisorSum P c n = ∑ p ∈ Q, c p := by
    simp only [primeDivisorSum, Q, mul_ite, mul_one, mul_zero, sum_filter]
  rw [heq]
  calc |∑ p ∈ Q, c p| ≤ ∑ p ∈ Q, |c p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Q, M := sum_le_sum fun p hp => hc p (mem_filter.mp hp).1
    _ = (Q.card : ℝ) * M := by simp
    _ ≤ 3 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) hM

/-- The very large prime contribution has uniformly bounded variance, with no
progression or distribution hypotheses (Proposition, Part 1).
-/
theorem variance_largePrimeDivisorSum_le {ι : Type*} (S : Sample ι)
    (P : Finset ℕ) (c : ℕ → ℝ) (n : ι → ℤ) {M x : ℝ}
    (hM : 0 ≤ M) (hx : 1 ≤ x) (hP : ∀ p ∈ P, p.Prime)
    (hc : ∀ p ∈ P, |c p| ≤ M) (hlower : ∀ p ∈ P, x ≤ p)
    (hn : ∀ i ∈ S.s, n i ≠ 0) (hsize : ∀ i ∈ S.s, ((n i).natAbs : ℝ) < x ^ 4) :
    S.variance (fun i => primeDivisorSum P c (n i)) ≤ 9 * M ^ 2 := by
  have h := S.variance_le_sq_of_abs_le (fun i => primeDivisorSum P c (n i))
    (by positivity : 0 ≤ 3 * M)
    (fun i hi => abs_primeDivisorSum_le_three_mul P c (n i) hM (hn i hi) hx
      (hsize i hi) hP hc hlower)
  nlinarith

end LambertDigits.Averages
