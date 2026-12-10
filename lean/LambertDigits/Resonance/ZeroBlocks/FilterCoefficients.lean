import LambertDigits.Resonance.ZeroBlocks.Coefficients
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Lattice.Fold

/-! # Literal coefficient filters in Corollary

The first sequence is Mathlib's integer Möbius function squared times the
actual divisor count. Coprimality filters use exceptional local factors at
the prime divisors of the fixed positive modulus.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- The literal coefficients `μ(n)^2 τ(n)` from `cor:binary-support`. -/
def squarefreeTauCoefficients (n : ℕ) : ℤ :=
  ArithmeticFunction.moebius n ^ 2 * tauCoefficients n

theorem squarefreeTauCoefficients_eq_ite (n : ℕ) :
    squarefreeTauCoefficients n = if Squarefree n then tauCoefficients n else 0 := by
  rw [squarefreeTauCoefficients, ArithmeticFunction.moebius_sq]
  split_ifs <;> simp

/-- Uniform local factors of `μ²τ`: one, two, then zero. -/
def squarefreeTauData : MData 2 where
  two_le_a := by decide
  G := fun v => if v ≤ 1 then v + 1 else 0
  G_zero := by norm_num
  G_one := by norm_num
  K := 2
  two_le_K := le_rfl
  growth := by
    intro v
    by_cases hv : v ≤ 1
    · simpa only [if_pos hv, tauData] using tauData.growth v
    · simp only [if_neg hv, Nat.cast_zero]
      positivity

/-- Membership uses the exact squarefree criterion for `Nat.factorization`. -/
theorem squarefreeTauCoefficients_isM : IsM 2 squarefreeTauCoefficients := by
  classical
  refine ⟨squarefreeTauData, fun n hn => ?_⟩
  rw [squarefreeTauCoefficients_eq_ite]
  by_cases hsq : Squarefree n
  · rw [if_pos hsq]
    simp only [tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau, MData.coeff, squarefreeTauData]
    rw [Nat.card_divisors (Nat.ne_of_gt hn), Nat.cast_prod, Nat.support_factorization]
    apply prod_congr rfl
    intro p hp
    rw [if_pos (hsq.natFactorization_le_one p)]
  · rw [if_neg hsq]
    have hex : ∃ p : ℕ, ¬n.factorization p ≤ 1 := by
      apply not_forall.mp
      intro hall
      exact hsq ((Nat.squarefree_iff_factorization_le_one (Nat.ne_of_gt hn)).mpr hall)
    obtain ⟨p, hp⟩ := hex
    have hpS : p ∈ n.factorization.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    symm
    apply prod_eq_zero hpS
    simp only [squarefreeTauData, if_neg hp, Nat.cast_zero]

theorem squarefreeTauCoefficients_isMStar : IsMStar 2 squarefreeTauCoefficients :=
  squarefreeTauCoefficients_isM.isMStar

theorem squarefreeTauCoefficients_nonneg (n : ℕ) : 0 ≤ squarefreeTauCoefficients n := by
  rw [squarefreeTauCoefficients_eq_ite]
  split_ifs
  · exact tauCoefficients_nonneg n
  · exact le_rfl

theorem squarefreeTau_support (n : ℕ) (hn : squarefreeTauCoefficients n ≠ 0) :
    Squarefree n := by
  by_contra h
  simp [squarefreeTauCoefficients_eq_ite, h] at hn

/-- The two local square exclusions already suffice for the binary density bound. -/
theorem squarefreeTau_support_four_nine (n : ℕ)
    (hn : squarefreeTauCoefficients n ≠ 0) : ¬4 ∣ n ∧ ¬9 ∣ n := by
  have hs := Nat.squarefree_iff_prime_squarefree.mp (squarefreeTau_support n hn)
  constructor
  · simpa using hs 2 (by decide)
  · simpa using hs 3 (by decide)

/-- Remove a finite set of primes from the active set. -/
def primesOutside (S : Finset ℕ) : Set ℕ := {p | Nat.Prime p ∧ p ∉ S}

theorem activeMertens_primesOutside (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ActiveMertens (primesOutside S) 1 := by
  classical
  have hall (x : ℝ) : activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x =
      ∑ p ∈ (⌊x⌋₊).primesLE, (p : ℝ)⁻¹ := by
    unfold activePrimeReciprocalSum
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    exact if_pos (Nat.mem_primesLE.mp hp).2
  have heq (x : ℝ) (hx : ((S.sup id : ℕ) : ℝ) ≤ x) :
      activePrimeReciprocalSum (primesOutside S) x =
        activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x -
          ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have hx0 : 0 ≤ x := (Nat.cast_nonneg (S.sup id)).trans hx
    have hsub : S ⊆ (⌊x⌋₊).primesLE := by
      intro p hp
      have hpx : (p : ℝ) ≤ x :=
        (show (p : ℝ) ≤ ((S.sup id : ℕ) : ℝ) by exact_mod_cast (le_sup (f := id) hp)).trans hx
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx0).mpr hpx, hS p hp⟩
    have hf : (⌊x⌋₊).primesLE.filter (fun p => p ∈ primesOutside S) =
        (⌊x⌋₊).primesLE \ S := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpF, hpP⟩ := mem_filter.mp hp
        exact mem_sdiff.mpr ⟨hpF, hpP.2⟩
      · intro hp
        obtain ⟨hpF, hpS⟩ := mem_sdiff.mp hp
        exact mem_filter.mpr ⟨hpF, (Nat.mem_primesLE.mp hpF).2, hpS⟩
    rw [activePrimeReciprocalSum, hf, sum_sdiff_eq_sub hsub, hall]
  obtain ⟨C, hC, hbound⟩ := activeMertens_all_primes
  refine ⟨C + |∑ p ∈ S, (p : ℝ)⁻¹|, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop ((S.sup id : ℕ) : ℝ)] with x hx hlarge
  rw [heq x hlarge]
  calc
    |activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x -
        ∑ p ∈ S, (p : ℝ)⁻¹ - 1 * Real.log (Real.log x)| =
      |(activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x -
          1 * Real.log (Real.log x)) - ∑ p ∈ S, (p : ℝ)⁻¹| := by congr 1; ring
    _ ≤ |activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x -
          1 * Real.log (Real.log x)| + |∑ p ∈ S, (p : ℝ)⁻¹| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (activePrimeReciprocalSum {p : ℕ | Nat.Prime p} x -
          1 * Real.log (Real.log x)) (-(∑ p ∈ S, (p : ℝ)⁻¹))
    _ ≤ C + |∑ p ∈ S, (p : ℝ)⁻¹| := add_le_add hx le_rfl

/-- Divisor coefficients restricted to integers coprime to a fixed modulus. -/
def coprimeTauCoefficients (q n : ℕ) : ℤ :=
  if Nat.Coprime n q then tauCoefficients n else 0

/-- The paper's explicit exceptional-prime data for a coprimality filter. -/
def coprimeTauData (q : ℕ) : MStarData 2 where
  two_le_a := by decide
  S₀ := q.primeFactors
  S₀_prime := fun _ hp => (Nat.mem_primeFactors.mp hp).1
  P₀ := primesOutside q.primeFactors
  P₀_prime := fun _ hp => hp.1
  P₀_disjoint := fun _ hp => hp.2
  G := fun _ v => v + 1
  H := fun _ v => if v = 0 then 1 else 0
  G_zero := by intros; rfl
  G_one_active := by intros; rfl
  G_one_inactive := by
    intro p hp hS hP
    exact (hP ⟨hp, hS⟩).elim
  H_zero := by intros; norm_num
  K := 2
  two_le_K := le_rfl
  C := fun _ => 1
  one_le_C := by intros; exact le_rfl
  G_growth := by intro p hp hS v; exact tauData.growth v
  H_growth := by
    intro p hp v
    by_cases hv : v = 0
    · simp [hv]
    · simp only [if_neg hv, Int.cast_zero, abs_zero, one_mul]
      positivity
  κ₀ := 1
  κ₀_pos := by norm_num
  active_mertens := activeMertens_primesOutside q.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1)

theorem coprimeTauCoefficients_isMStar {q : ℕ} (hq : 0 < q) :
    IsMStar 2 (coprimeTauCoefficients q) := by
  classical
  refine ⟨coprimeTauData q, fun n hn => ?_⟩
  by_cases hc : Nat.Coprime n q
  · have hdis : Disjoint n.factorization.support q.primeFactors := by
      simpa only [Nat.support_factorization] using hc.disjoint_primeFactors
    have hz (p : ℕ) (hp : p ∈ q.primeFactors) : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hn'
      exact (Finset.disjoint_left.mp hdis) hn' hp
    have hh : (∏ p ∈ q.primeFactors, (if n.factorization p = 0 then (1 : ℤ) else 0)) = 1 :=
      prod_eq_one (fun p hp => by rw [if_pos (hz p hp)])
    rw [coprimeTauCoefficients, if_pos hc]
    simp only [MStarData.coeff, coprimeTauData, hh, one_mul,
      sdiff_eq_self_of_disjoint hdis, tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
    rw [Nat.card_divisors (Nat.ne_of_gt hn), Nat.cast_prod, Nat.support_factorization]
  · have hdis : ¬Disjoint n.primeFactors q.primeFactors := by
      rw [Nat.disjoint_primeFactors (Nat.ne_of_gt hn) (Nat.ne_of_gt hq)]
      exact hc
    obtain ⟨p, hpn, hpq⟩ := Finset.not_disjoint_iff.mp hdis
    have hv : n.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hpn
    have hh : (∏ p ∈ q.primeFactors, (if n.factorization p = 0 then (1 : ℤ) else 0)) = 0 :=
      prod_eq_zero hpq (by rw [if_neg hv])
    simp only [coprimeTauCoefficients, if_neg hc, MStarData.coeff, coprimeTauData, hh, zero_mul]

theorem coprimeTauCoefficients_nonneg (q n : ℕ) : 0 ≤ coprimeTauCoefficients q n := by
  unfold coprimeTauCoefficients
  split_ifs
  · exact tauCoefficients_nonneg n
  · exact le_rfl

theorem coprimeTau_support (q n : ℕ) (hn : coprimeTauCoefficients q n ≠ 0) : Nat.Coprime n q := by
  by_contra h
  simp [coprimeTauCoefficients, h] at hn

theorem coprimeTau_support_not_dvd {q : ℕ} (hq : 2 ≤ q) (n : ℕ)
    (hn : coprimeTauCoefficients q n ≠ 0) : ¬q ∣ n := by
  intro hd
  have hh : Nat.Coprime q q := (coprimeTau_support q n hn).coprime_dvd_left hd
  have he : q = 1 := by simpa only [Nat.Coprime, Nat.gcd_self] using hh
  omega

/-- Equality with the literal restricted positive-index divisor series. -/
theorem seriesValue_coprimeTau_eq (B q : ℕ) :
    seriesValue B (coprimeTauCoefficients q) =
      ∑' n : {n : ℕ+ // Nat.Coprime (n : ℕ) q},
        (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n.val : ℕ) : ℝ) / (B : ℝ) ^ (n.val : ℕ) := by
  unfold seriesValue
  calc
    _ = ∑' n : ℕ+, ({n : ℕ+ | Nat.Coprime (n : ℕ) q} : Set ℕ+).indicator
        (fun n => (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) n := by
      apply tsum_congr
      intro n
      unfold coprimeTauCoefficients tauCoefficients
      by_cases hc : Nat.Coprime (n : ℕ) q
      · rw [if_pos hc, Set.indicator_of_mem (s := {n : ℕ+ | Nat.Coprime (n : ℕ) q}) hc]
        simp only [Int.cast_natCast]
      · rw [if_neg hc, Set.indicator_of_notMem (s := {n : ℕ+ | Nat.Coprime (n : ℕ) q}) hc]
        simp
    _ = _ := (tsum_subtype {n : ℕ+ | Nat.Coprime (n : ℕ) q}
      (fun n : ℕ+ => (LambertDigits.Digits.Foundation.BinaryObstruction.tau (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ))).symm

#print axioms squarefreeTauCoefficients_isMStar
#print axioms coprimeTauCoefficients_isMStar

end LambertDigits.Resonance.ZeroBlocks
