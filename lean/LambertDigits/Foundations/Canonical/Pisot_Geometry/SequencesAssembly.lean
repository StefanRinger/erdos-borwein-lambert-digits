

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import LambertDigits.Foundations.Canonical.Foundations_Entropy.NormalityDefinitions
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ArithmeticAssembly
import LambertDigits.Foundations.Canonical.Pisot_Geometry.Integer
import LambertDigits.Pisot.Geometry.Series
import LambertDigits.Pisot.Geometry.TorusAssembly

section Sequences_000

/-!
# The additive criterion in integer Pisot bases

This is an interface adapter for the existing additive normality theorem.
It identifies the positive-index series, the two active-prime index types,
and the already proved full-greedy normality convention for integer bases.
It makes no assertion about noninteger Pisot bases.
-/

namespace LambertDigits.Pisot.Geometry

/-- Reindexing the positive natural numbers gives the existing arithmetic
series, with no change to its coefficients or initial index. -/
theorem betaSeries_natCast_eq_additiveSeries (B : ℕ) (f : ℕ → ℤ) :
    betaSeries (B : ℝ) f = LambertDigits.Averages.additiveSeries B f := by
  simpa only [betaSeries, LambertDigits.Averages.additiveSeries] using
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (f n : ℝ) / (B : ℝ) ^ n))

/-- Summing over the subtype of primes is equivalent to summing the
prime-supported indicator on all natural numbers. -/
theorem active_prime_divergence_iff_preparation (f : ℕ → ℤ) :
    ActivePrimeDivergence f ↔ LambertDigits.Averages.HasDivergentActivePrimes f := by
  classical
  have hind : ({n : ℕ | n.Prime}.indicator
      (fun n : ℕ => if f n = 0 then (0 : ℝ) else (n : ℝ)⁻¹)) =
      LambertDigits.Averages.activePrimeReciprocals f := by
    funext n
    by_cases hp : n.Prime <;> by_cases hf : f n = 0 <;>
      simp [LambertDigits.Averages.activePrimeReciprocals, Set.indicator, hp, hf, one_div]
  unfold ActivePrimeDivergence LambertDigits.Averages.HasDivergentActivePrimes
  apply not_congr
  change Summable ((fun n : ℕ => if f n = 0 then (0 : ℝ) else (n : ℝ)⁻¹) ∘
      ((↑) : {n : ℕ // n.Prime} → ℕ)) ↔
    Summable (LambertDigits.Averages.activePrimeReciprocals f)
  have hsub := summable_subtype_iff_indicator
    (s := {n : ℕ | n.Prime})
    (f := fun n : ℕ => if f n = 0 then (0 : ℝ) else (n : ℝ)⁻¹)
  rw [hind] at hsub
  convert! hsub using 1

/-- Theorem for every integer base at least two, with the literal
additivity and existential prime-power growth hypotheses of the paper.
-/
theorem theorem_E_ii_integer (B : ℕ) (hB : 2 ≤ B) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    IsBetaNormal (B : ℝ) (betaSeries (B : ℝ) f) ↔ ActivePrimeDivergence f := by
  obtain ⟨C, hC⟩ := hgrowth
  have htwo : |(f 2 : ℝ)| ≤ C := by
    simpa only [pow_one, Nat.cast_one, mul_one] using hC 2 1 Nat.prime_two le_rfl
  have hC0 : 0 ≤ C := (abs_nonneg _).trans htwo
  have hB0 : 0 < B := by omega
  rw [isBetaNormal_natCast_iff B hB, LambertDigits.Foundations.Entropy.is_normal_iff_preparation hB0,
    betaSeries_natCast_eq_additiveSeries,
    LambertDigits.Averages.additiveSeries_isNormal_iff hf hB hC0 hC]
  exact (active_prime_divergence_iff_preparation f).symm

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.betaSeries_natCast_eq_additiveSeries
#print axioms LambertDigits.Pisot.Geometry.active_prime_divergence_iff_preparation
#print axioms LambertDigits.Pisot.Geometry.theorem_E_ii_integer

set_option pp.proofs false in
#print LambertDigits.Pisot.Geometry.theorem_E_ii_integer
end Sequences_000

section Sequences_001

/-!
# Convergence to the actual beta-series value

The base is any real number greater than one. Mathlib's differentiated
geometric series controls a linear coefficient majorant. The divisor and
additive cases reuse the existing coefficient bounds. Every `HasSum` target
is the already defined `betaSeries`, with its positive-index convention.
-/

namespace LambertDigits.Pisot.Geometry

/-- Reindex the actual positive-index beta series by natural successors. -/
theorem betaSeries_eq_tsum_succ (β : ℝ) (u : ℕ → ℤ) :
    betaSeries β u = ∑' n : ℕ, (u (n + 1) : ℝ) / β ^ (n + 1) := by
  simpa only [betaSeries] using
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (u n : ℝ) / β ^ n))

/-- A linear bound on positive coefficients gives absolute convergence
in every real base greater than one. The value at zero is unrestricted. -/
theorem summable_betaSeries_of_linear_bound {β : ℝ} (hβ : 1 < β)
    {u : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → |(u n : ℝ)| ≤ C * (n : ℝ)) :
    Summable (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) := by
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ.le
  have hr : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hβ0)]
    exact inv_lt_one_of_one_lt₀ hβ
  have hk : Summable (fun n : ℕ => (n : ℝ) * (β⁻¹) ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hshift := (summable_nat_add_iff 1).mpr (hk.mul_left C)
  refine hshift.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hβ0 _)]
  calc
    _ ≤ (C * (n + 1 : ℕ)) / β ^ (n + 1) :=
      div_le_div_of_nonneg_right (hbound (n + 1) (by omega)) (pow_nonneg hβ0 _)
    _ = C * ((n + 1 : ℕ) * (β⁻¹) ^ (n + 1)) := by
      rw [div_eq_mul_inv, inv_pow]
      ring

/-- The convergent successor-index series has exactly the paper's
already defined beta-series value. -/
theorem hasSum_betaSeries_of_linear_bound {β : ℝ} (hβ : 1 < β)
    {u : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → |(u n : ℝ)| ≤ C * (n : ℝ)) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β u) := by
  rw [betaSeries_eq_tsum_succ]
  exact (summable_betaSeries_of_linear_bound hβ hbound).hasSum

/-- The existing positive-divisor sequence converges to its beta series
under reciprocal absolute summability of arbitrary signed coefficients. -/
theorem hasSum_betaSeries_lambertDivisorSum {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    HasSum (fun n : ℕ => (LambertDigits.Averages.lambertDivisorSum c (n + 1) : ℝ) /
      β ^ (n + 1)) (betaSeries β (LambertDigits.Averages.lambertDivisorSum c)) := by
  exact hasSum_betaSeries_of_linear_bound hβ
    (fun _ hn => LambertDigits.Averages.abs_lambertDivisorSum_le_mass hc hn)

/-- The full divisor sum, including `c 1`, converges to the actual beta
series. No additivity of the resulting coefficient sequence is required. -/
theorem hasSum_betaSeries_fullDivisorSum {β : ℝ} (hβ : 1 < β)
    {c : ℕ → ℤ} (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    HasSum (fun n : ℕ => (fullDivisorSum c (n + 1) : ℝ) / β ^ (n + 1))
      (betaSeries β (fullDivisorSum c)) := by
  apply hasSum_betaSeries_of_linear_bound hβ
    (C := |(c 1 : ℝ)| + LambertDigits.Averages.reciprocalCoeffMass c)
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [fullDivisorSum_eq_c1_add_lambertDivisorSum c (by omega : n ≠ 0), Int.cast_add]
  calc
    _ ≤ |(c 1 : ℝ)| + |(LambertDigits.Averages.lambertDivisorSum c n : ℝ)| := abs_add_le _ _
    _ ≤ |(c 1 : ℝ)| + LambertDigits.Averages.reciprocalCoeffMass c * n :=
      add_le_add le_rfl (LambertDigits.Averages.abs_lambertDivisorSum_le_mass hc hn)
    _ ≤ |(c 1 : ℝ)| * n + LambertDigits.Averages.reciprocalCoeffMass c * n := by
      apply add_le_add _ le_rfl
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR (abs_nonneg (c 1 : ℝ))
    _ = _ := by ring

/-- The existing additive growth theorem supplies the linear majorant
in every real beta base. Nonnegativity of the bound follows at `p=2`, `j=1`. -/
theorem hasSum_betaSeries_of_primePowerBound {β : ℝ} (hβ : 1 < β)
    {f : ℕ → ℤ} (hf : LambertDigits.Averages.IsArithmeticAdditive f)
    {C : ℝ} (hC : LambertDigits.Averages.PrimePowerBound f C) :
    HasSum (fun n : ℕ => (f (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β f) := by
  have htwo : |(f 2 : ℝ)| ≤ C := by
    simpa only [pow_one, Nat.cast_one, mul_one] using hC 2 1 Nat.prime_two le_rfl
  have hC0 : 0 ≤ C := (abs_nonneg _).trans htwo
  exact hasSum_betaSeries_of_linear_bound hβ
    (fun _ hn => hf.abs_le_mul_self hC0 hC (by omega))

/-- The literal additive hypotheses of Theorem justify its actual
series in every real base greater than one.
-/
theorem hasSum_betaSeries_of_additive_growth {β : ℝ} (hβ : 1 < β)
    {f : ℕ → ℤ}
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) :
    HasSum (fun n : ℕ => (f (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β f) := by
  obtain ⟨C, hC⟩ := hgrowth
  exact hasSum_betaSeries_of_primePowerBound hβ hf hC

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_linear_bound
#print axioms LambertDigits.Pisot.Geometry.hasSum_betaSeries_fullDivisorSum
#print axioms LambertDigits.Pisot.Geometry.hasSum_betaSeries_of_additive_growth
end Sequences_001

section Sequences_002

section ResiduePreparation_0

/-!
# Exact divisor counts for the finite Katai argument

The reindexing is over positive natural indices. The centered divisor
weight is controlled by exact floor counts, with an explicit error
independent of the tested sequence and of any multiplicative function.
-/

open Finset

namespace LambertDigits.Averages

/-- Reindex the positive multiples of p, without any endpoint error. -/
theorem sum_Icc_dvd_eq_sum_mul {G : Type*} [AddCommMonoid G]
    {p : ℕ} (hp : 0 < p) (N : ℕ) (F : ℕ → G) :
    (∑ n ∈ Icc 1 N, if p ∣ n then F n else 0) =
      ∑ m ∈ Icc 1 (N / p), F (p * m) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm
    have hm1 := (mem_Icc.mp hm).1
    have hmN := (mem_Icc.mp hm).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right p m⟩
    exact (Nat.mul_le_mul_left p hmN).trans (Nat.mul_div_le N p)
  · intro m _ k _ hmk
    exact Nat.eq_of_mul_eq_mul_left hp hmk
  · intro n hn
    obtain ⟨hnI, hpd⟩ := mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hpd
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have := (mem_Icc.mp hnI).1
      by_contra h
      have hm : m = 0 := by omega
      simp [hm] at this
    · exact (Nat.le_div_iff_mul_le hp).mpr (by
        simpa only [mul_comm] using (mem_Icc.mp hnI).2)
  · intro m _
    rfl

/-- The exact positive-prefix count of divisibility indicators. -/
theorem sum_Icc_dvd_indicator_eq (N p : ℕ) :
    (∑ n ∈ Icc 1 N, if p ∣ n then (1 : ℝ) else 0) = (N / p : ℕ) := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_prefix_multiples]

/-- The floor count is at most its real density prediction. -/
theorem sum_Icc_dvd_indicator_le (N : ℕ) {p : ℕ} (_hp : 0 < p) :
    (∑ n ∈ Icc 1 N, if p ∣ n then (1 : ℝ) else 0) ≤ (N : ℝ) / p := by
  rw [sum_Icc_dvd_indicator_eq]
  exact Nat.cast_div_le

/-- The lower floor estimate loses at most one per selected prime. -/
theorem real_div_sub_one_le_nat_div (N : ℕ) {p : ℕ} (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
  have hrem := Nat.mod_lt N hp
  have heq := Nat.mod_add_div N p
  have hlt : N < p * (N / p + 1) := by nlinarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hreal : (N : ℝ) < (p : ℝ) * ((N / p : ℕ) + 1) := by exact_mod_cast hlt
  have hh : (N : ℝ) / p < (N / p : ℕ) + 1 :=
    (div_lt_iff₀ hpR).mpr (by simpa only [mul_comm] using hreal)
  linarith

/-- Number of selected prime divisors of n, viewed as a real weight. -/
noncomputable def kataiPrimeWeight (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0

/-- Reciprocal mass of the selected primes. -/
noncomputable def kataiPrimeMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

theorem kataiPrimeWeight_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ kataiPrimeWeight P n := by
  apply sum_nonneg
  intro p _
  split_ifs <;> norm_num

theorem kataiPrimeMass_nonneg (P : Finset ℕ) : 0 ≤ kataiPrimeMass P := by
  apply sum_nonneg
  intro p _
  positivity

/-- The exact first moment of the divisor weight is a sum of floors. -/
theorem sum_kataiPrimeWeight_eq (P : Finset ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, kataiPrimeWeight P n) = ∑ p ∈ P, ((N / p : ℕ) : ℝ) := by
  unfold kataiPrimeWeight
  rw [sum_comm]
  exact sum_congr rfl (fun p _ => sum_Icc_dvd_indicator_eq N p)

/-- Lower first moment, with an explicit one-per-prime endpoint loss. -/
theorem sum_kataiPrimeWeight_lower (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (N : ℝ) * kataiPrimeMass P - P.card ≤ ∑ n ∈ Icc 1 N, kataiPrimeWeight P n := by
  rw [sum_kataiPrimeWeight_eq]
  calc
    _ = ∑ p ∈ P, ((N : ℝ) / p - 1) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
        kataiPrimeMass, mul_sum, mul_one_div]
    _ ≤ _ := sum_le_sum (fun p hp => real_div_sub_one_le_nat_div N (hP p hp).pos)

/-- Off the diagonal the simultaneous divisibility event has density
at most 1/(p q); the diagonal is kept with its full 1/p contribution. -/
theorem sum_katai_pair_indicator_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
      (if p = q then (N : ℝ) / p else 0) + (N : ℝ) * (1 / p) * (1 / q) := by
  by_cases hpq : p = q
  · subst q
    simp only [and_self, ite_true]
    exact (sum_Icc_dvd_indicator_le N hp.pos).trans
      (le_add_of_nonneg_right (by positivity))
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have heq (n : ℕ) : p ∣ n ∧ q ∣ n ↔ p * q ∣ n := by
      constructor
      · rintro ⟨hpn, hqn⟩
        exact hcop.mul_dvd_of_dvd_of_dvd hpn hqn
      · intro h
        exact ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩
    simp only [heq, if_neg hpq, zero_add]
    calc _ ≤ (N : ℝ) / (p * q : ℕ) :=
        sum_Icc_dvd_indicator_le N (mul_pos hp.pos hq.pos)
      _ = _ := by push_cast; ring

/-- The second moment is bounded by its diagonal mass plus the square
of the reciprocal prime mass. No independence approximation is used. -/
theorem sum_kataiPrimeWeight_sq_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (kataiPrimeWeight P n) ^ 2) ≤
      (N : ℝ) * kataiPrimeMass P + (N : ℝ) * (kataiPrimeMass P) ^ 2 := by
  have hsq (n : ℕ) : (kataiPrimeWeight P n) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
    simp only [kataiPrimeWeight, pow_two, sum_mul, mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
  have hdiag : (∑ p ∈ P, ∑ q ∈ P, if p = q then (N : ℝ) / p else 0) =
      (N : ℝ) * kataiPrimeMass P := by
    rw [kataiPrimeMass, mul_sum]
    apply sum_congr rfl
    intro p hp
    simp [hp, div_eq_mul_inv]
  have hprod : (∑ p ∈ P, ∑ q ∈ P, (N : ℝ) * (1 / p) * (1 / q)) =
      (N : ℝ) * (kataiPrimeMass P) ^ 2 := by
    simp only [← mul_sum]
    rw [← sum_mul, ← mul_sum]
    unfold kataiPrimeMass
    ring
  calc _ = ∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ q ∈ P,
        if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := sum_congr rfl (fun n _ => hsq n)
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 N,
        if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((if p = q then (N : ℝ) / p else 0) + (N : ℝ) * (1 / p) * (1 / q)) := by
      apply sum_le_sum
      intro p hp
      exact sum_le_sum (fun q hq => sum_katai_pair_indicator_le (hP p hp) (hP q hq) N)
    _ = _ := by simp only [sum_add_distrib, hdiag, hprod]

/-- The centered raw variance needed by Katai, with exact finite-prefix
quantifiers and no dependence on the tested bounded sequence. -/
theorem kataiPrimeWeight_sq_deviation_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (kataiPrimeWeight P n - kataiPrimeMass P) ^ 2) ≤
      (N : ℝ) * kataiPrimeMass P + 2 * kataiPrimeMass P * P.card := by
  have hL := kataiPrimeMass_nonneg P
  have hfirst := sum_kataiPrimeWeight_lower P hP N
  have hsecond := sum_kataiPrimeWeight_sq_le P hP N
  have heq : (∑ n ∈ Icc 1 N, (kataiPrimeWeight P n - kataiPrimeMass P) ^ 2) =
      (∑ n ∈ Icc 1 N, (kataiPrimeWeight P n) ^ 2) -
      2 * kataiPrimeMass P * (∑ n ∈ Icc 1 N, kataiPrimeWeight P n) +
      (N : ℝ) * (kataiPrimeMass P) ^ 2 := by
    have hcross : (∑ n ∈ Icc 1 N, 2 * kataiPrimeWeight P n * kataiPrimeMass P) =
        2 * kataiPrimeMass P * (∑ n ∈ Icc 1 N, kataiPrimeWeight P n) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, hcross]
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [heq]
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hfirst)]

/-- Removing finitely many exceptional primes still permits a finite
prime set of arbitrarily large reciprocal mass. The set is selected
before any sample-length limit in the Katai argument. -/
theorem exists_kataiPrimeSet_avoiding (E : Finset ℕ) (L : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ∉ E) ∧ L < kataiPrimeMass P := by
  classical
  by_contra h
  push Not at h
  let f : ℕ → ℝ := fun p => if p.Prime ∧ p ∉ E then 1 / p else 0
  have hfnonneg : 0 ≤ f := by
    intro p
    dsimp [f]
    split_ifs <;> positivity
  have hbound (S : Finset ℕ) : ∑ p ∈ S, f p ≤ L := by
    let P := S.filter (fun p => p.Prime ∧ p ∉ E)
    have hP : ∀ p ∈ P, p.Prime ∧ p ∉ E := fun p hp => (mem_filter.mp hp).2
    have hh := h P hP
    simpa only [kataiPrimeMass, P, sum_filter, f] using hh
  have hf : Summable f := summable_of_sum_le hfnonneg hbound
  let g : ℕ → ℝ := fun p => if p ∈ E then (if p.Prime then 1 / p else 0) else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := E) (by
    intro p hp
    simp [g, hp])
  apply not_summable_one_div_on_primes
  apply (hf.add hg).congr
  intro p
  by_cases hp : p.Prime <;> by_cases hE : p ∈ E <;>
    simp [f, g, hp, hE, Set.indicator]

end LambertDigits.Averages

end ResiduePreparation_0

section ResiduePreparation_1

/-!
# A finite Katai inequality uniform over multiplicative weights

All sums are actual positive-prefix sums. Exact divisor reindexing,
Cauchy--Schwarz, and bounded multiplicativity away from repeated prime
factors produce a finite squared bound whose right-hand side is
independent of the tested multiplicative weight.
-/

open Finset
open scoped ComplexConjugate

namespace LambertDigits.Averages

/-- Absolute off-diagonal prime-dilation correlations with their exact
common cutoff. This error does not involve the multiplicative weight. -/
noncomputable def kataiPairError (a : ℕ → ℂ) (P : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if p = q then 0 else
    ‖∑ m ∈ Icc 1 (N / max p q), a (p * m) * conj (a (q * m))‖

/-- One clipped prime column in the bilinear replacement. -/
noncomputable def kataiPrimeColumn (a g : ℕ → ℂ) (N p m : ℕ) : ℂ :=
  if p * m ≤ N then g p * a (p * m) else 0

/-- The reindexed divisor-weighted original sum. -/
noncomputable def kataiDivisorSum (P : Finset ℕ) (a g : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), a (p * m) * g (p * m)

/-- The multiplicative bilinear replacement, with its original finite cutoff. -/
noncomputable def kataiBilinearSum (P : Finset ℕ) (a g : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 N, g m * ∑ p ∈ P, kataiPrimeColumn a g N p m

/-- Finite complex Cauchy--Schwarz in a form exposing only squared norms. -/
theorem katai_norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun _ _ => norm_nonneg _))).mpr
        (norm_sum_le _ _)
    _ ≤ _ := by
      simpa only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one, mul_comm] using
        sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1 : ℝ))

/-- A finite Gram expansion, with absolute pair correlations after the
sample sum has been taken. -/
theorem katai_gram_bound {ι κ : Type*} (s : Finset ι) (P : Finset κ)
    (v : κ → ι → ℂ) :
    (∑ i ∈ s, ‖∑ p ∈ P, v p i‖ ^ 2) ≤
      ∑ p ∈ P, ∑ q ∈ P, ‖∑ i ∈ s, v p i * conj (v q i)‖ := by
  have heq (i : ι) : ‖∑ p ∈ P, v p i‖ ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (v p i * conj (v q i)).re := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
    simp only [map_sum, sum_mul, mul_sum, Complex.re_sum]
    exact sum_comm
  simp_rw [heq]
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ i ∈ s, (v p i * conj (v q i)).re := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ = ∑ p ∈ P, ∑ q ∈ P, (∑ i ∈ s, v p i * conj (v q i)).re := by
      simp only [Complex.re_sum]
    _ ≤ _ := sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => Complex.re_le_norm _))

/-- A bounded final cutoff may be imposed before or after a positive-prefix sum. -/
theorem katai_sum_Icc_cutoff {G : Type*} [AddCommMonoid G] (F : ℕ → G)
    {K N : ℕ} (hKN : K ≤ N) :
    (∑ m ∈ Icc 1 N, if m ≤ K then F m else 0) = ∑ m ∈ Icc 1 K, F m := by
  have hs : (∑ m ∈ Icc 1 K, if m ≤ K then F m else 0) =
      ∑ m ∈ Icc 1 N, if m ≤ K then F m else 0 := by
    apply sum_subset (Icc_subset_Icc_right hKN)
    intro m hm hn
    have hm1 := (mem_Icc.mp hm).1
    have hnot : ¬ m ≤ K := by intro h; exact hn (mem_Icc.mpr ⟨hm1, h⟩)
    simp only [if_neg hnot]
  rw [← hs]
  exact sum_congr rfl (fun m hm => if_pos (mem_Icc.mp hm).2)

/-- The intersection of two clipped columns has the exact cutoff N/max(p,q). -/
theorem katai_column_pair_sum {p q : ℕ} (hp : 0 < p) (_hq : 0 < q)
    (a g : ℕ → ℂ) (N : ℕ) :
    (∑ m ∈ Icc 1 N, kataiPrimeColumn a g N p m * conj (kataiPrimeColumn a g N q m)) =
      (g p * conj (g q)) *
        ∑ m ∈ Icc 1 (N / max p q), a (p * m) * conj (a (q * m)) := by
  have hmax : 0 < max p q := lt_of_lt_of_le hp (le_max_left _ _)
  have hcut (m : ℕ) : p * m ≤ N ∧ q * m ≤ N ↔ m ≤ N / max p q := by
    rw [Nat.le_div_iff_mul_le hmax]
    rcases le_total p q with h | h
    · rw [max_eq_right h]
      constructor
      · intro hh; simpa only [mul_comm] using hh.2
      · intro hh
        have hqm : q * m ≤ N := by simpa only [mul_comm] using hh
        exact ⟨(Nat.mul_le_mul_right m h).trans hqm, hqm⟩
    · rw [max_eq_left h]
      constructor
      · intro hh; simpa only [mul_comm] using hh.1
      · intro hh
        have hpm : p * m ≤ N := by simpa only [mul_comm] using hh
        exact ⟨hpm, (Nat.mul_le_mul_right m h).trans hpm⟩
  have heq (m : ℕ) : kataiPrimeColumn a g N p m * conj (kataiPrimeColumn a g N q m) =
      if m ≤ N / max p q then (g p * conj (g q)) *
        (a (p * m) * conj (a (q * m))) else 0 := by
    by_cases hpm : p * m ≤ N <;> by_cases hqm : q * m ≤ N
    · have hm := (hcut m).mp ⟨hpm, hqm⟩
      simp only [kataiPrimeColumn, if_pos hpm, if_pos hqm, if_pos hm, map_mul]
      ring
    · have hm : ¬m ≤ N / max p q := fun h => hqm ((hcut m).mpr h).2
      simp only [kataiPrimeColumn, if_pos hpm, if_neg hqm, if_neg hm, map_zero, mul_zero]
    · have hm : ¬m ≤ N / max p q := fun h => hpm ((hcut m).mpr h).1
      simp only [kataiPrimeColumn, if_neg hpm, if_pos hqm, if_neg hm, zero_mul]
    · have hm : ¬m ≤ N / max p q := fun h => hpm ((hcut m).mpr h).1
      simp only [kataiPrimeColumn, if_neg hpm, if_neg hqm, if_neg hm, zero_mul]
  simp_rw [heq]
  rw [katai_sum_Icc_cutoff _ (Nat.div_le_self _ _), mul_sum]

/-- A diagonal dilation correlation is bounded by the exact number of its terms. -/
theorem katai_diagonal_bound (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (p N : ℕ) :
    ‖∑ m ∈ Icc 1 (N / p), a (p * m) * conj (a (p * m))‖ ≤ (N : ℝ) / p := by
  calc _ ≤ ∑ m ∈ Icc 1 (N / p), ‖a (p * m) * conj (a (p * m))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc 1 (N / p), (1 : ℝ) := by
      apply sum_le_sum
      intro m _
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (ha _) (ha _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (N / p : ℕ) := by simp
    _ ≤ _ := Nat.cast_div_le

/-- Cauchy--Schwarz leaves only diagonal mass and off-diagonal a-correlations,
uniformly over all bounded values of g. Multiplicativity is not used here. -/
theorem katai_bilinear_sq_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a g : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (N : ℕ) :
    ‖kataiBilinearSum P a g N‖ ^ 2 ≤
      (N : ℝ) * ((N : ℝ) * kataiPrimeMass P + kataiPairError a P N) := by
  have hcs : ‖kataiBilinearSum P a g N‖ ^ 2 ≤
      (N : ℝ) * ∑ m ∈ Icc 1 N, ‖∑ p ∈ P, kataiPrimeColumn a g N p m‖ ^ 2 := by
    have hh := katai_norm_sum_sq_le (Icc 1 N)
      (fun m => g m * ∑ p ∈ P, kataiPrimeColumn a g N p m)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    apply sum_le_sum
    intro m _
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg m) (norm_nonneg _)
  have hgram := katai_gram_bound (Icc 1 N) P (kataiPrimeColumn a g N)
  have hpair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      ‖∑ m ∈ Icc 1 N, kataiPrimeColumn a g N p m * conj (kataiPrimeColumn a g N q m)‖ ≤
        (if p = q then (N : ℝ) / p else 0) +
        (if p = q then 0 else
          ‖∑ m ∈ Icc 1 (N / max p q), a (p * m) * conj (a (q * m))‖) := by
    rw [katai_column_pair_sum (hP p hp).pos (hP q hq).pos, norm_mul]
    have hcoef : ‖g p * conj (g q)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      simpa only [one_mul] using mul_le_mul (hg p) (hg q) (norm_nonneg _) (by norm_num)
    have hbound := mul_le_mul_of_nonneg_right hcoef
      (norm_nonneg (∑ m ∈ Icc 1 (N / max p q), a (p * m) * conj (a (q * m))))
    simp only [one_mul] at hbound
    by_cases hpq : p = q
    · subst q
      simp only [max_self] at hbound
      simpa only [if_true, max_self, add_zero] using hbound.trans (katai_diagonal_bound a ha p N)
    · simpa only [if_neg hpq, zero_add] using hbound
  have hs : (∑ m ∈ Icc 1 N, ‖∑ p ∈ P, kataiPrimeColumn a g N p m‖ ^ 2) ≤
      (N : ℝ) * kataiPrimeMass P + kataiPairError a P N := by
    apply hgram.trans
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P,
          ((if p = q then (N : ℝ) / p else 0) +
          (if p = q then 0 else
            ‖∑ m ∈ Icc 1 (N / max p q), a (p * m) * conj (a (q * m))‖)) :=
        sum_le_sum (fun p hp => sum_le_sum (hpair p hp))
      _ = _ := by
        simp only [sum_add_distrib, kataiPairError, kataiPrimeMass, mul_sum, mul_one_div]
        congr 1
        apply sum_congr rfl
        intro p hp
        simp [hp]
  exact hcs.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N))

/-- Exact divisor reindexing identifies the inserted prime weight. -/
theorem kataiDivisorSum_eq_weighted (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a g : ℕ → ℂ) (N : ℕ) :
    kataiDivisorSum P a g N =
      ∑ n ∈ Icc 1 N, (kataiPrimeWeight P n : ℂ) * (a n * g n) := by
  have heq (n : ℕ) : (kataiPrimeWeight P n : ℂ) * (a n * g n) =
      ∑ p ∈ P, if p ∣ n then a n * g n else 0 := by
    simp only [kataiPrimeWeight, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      Complex.ofReal_natCast]
  simp_rw [heq]
  rw [sum_comm]
  unfold kataiDivisorSum
  apply sum_congr rfl
  intro p hp
  exact (sum_Icc_dvd_eq_sum_mul (hP p hp).pos N (fun n => a n * g n)).symm

/-- Inserting W/L is controlled by the actual centered prime-divisor
variance, uniformly over all bounded a and g. -/
theorem katai_insertion_sq_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a g : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (N : ℕ) :
    ‖(kataiPrimeMass P : ℂ) * (∑ n ∈ Icc 1 N, a n * g n) -
      kataiDivisorSum P a g N‖ ^ 2 ≤
      (N : ℝ) * ((N : ℝ) * kataiPrimeMass P + 2 * kataiPrimeMass P * P.card) := by
  let F : ℕ → ℂ := fun n => ((kataiPrimeMass P - kataiPrimeWeight P n : ℝ) : ℂ) * (a n * g n)
  have heq : (kataiPrimeMass P : ℂ) * (∑ n ∈ Icc 1 N, a n * g n) -
      kataiDivisorSum P a g N = ∑ n ∈ Icc 1 N, F n := by
    rw [kataiDivisorSum_eq_weighted P hP, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    simp only [F, Complex.ofReal_sub, sub_mul]
  rw [heq]
  have hcs := katai_norm_sum_sq_le (Icc 1 N) F
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  calc
    (∑ n ∈ Icc 1 N, ‖F n‖ ^ 2) ≤
        ∑ n ∈ Icc 1 N, (kataiPrimeWeight P n - kataiPrimeMass P) ^ 2 := by
      apply sum_le_sum
      intro n _
      have hprod : ‖a n * g n‖ ≤ 1 := by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (ha n) (hg n) (norm_nonneg _) (by norm_num)
      have hnorm : ‖F n‖ ≤ |kataiPrimeWeight P n - kataiPrimeMass P| := by
        dsimp [F]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ |kataiPrimeMass P - kataiPrimeWeight P n| * 1 :=
            mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = _ := by rw [mul_one, abs_sub_comm]
      simpa only [sq_abs] using (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr hnorm
    _ ≤ _ := kataiPrimeWeight_sq_deviation_le P hP N

/-- Reversing the finite sums puts the bilinear replacement into the
same exact divisor ranges as the original weighted sum. -/
theorem kataiBilinearSum_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a g : ℕ → ℂ) (N : ℕ) :
    kataiBilinearSum P a g N =
      ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), a (p * m) * (g p * g m) := by
  unfold kataiBilinearSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have heq (m : ℕ) : g m * kataiPrimeColumn a g N p m =
      if m ≤ N / p then a (p * m) * (g p * g m) else 0 := by
    have hiff : p * m ≤ N ↔ m ≤ N / p := by
      rw [Nat.le_div_iff_mul_le (hP p hp).pos, mul_comm]
    by_cases hm : p * m ≤ N
    · simp only [kataiPrimeColumn, if_pos hm, if_pos (hiff.mp hm)]
      ring
    · simp only [kataiPrimeColumn, if_neg hm, if_neg (fun h => hm (hiff.mpr h)), mul_zero]
  simp_rw [heq]
  exact katai_sum_Icc_cutoff _ (Nat.div_le_self _ _)

/-- Repeated-prime inputs are the only possible multiplicativity errors.
Their exact density is at most 1/p², with no hidden endpoint error. -/
theorem katai_multiplicative_replacement_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a g : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    ‖kataiDivisorSum P a g N - kataiBilinearSum P a g N‖ ≤
      2 * (N : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
  have heq : kataiDivisorSum P a g N - kataiBilinearSum P a g N =
      ∑ p ∈ P, ∑ m ∈ Icc 1 (N / p), a (p * m) * (g (p * m) - g p * g m) := by
    rw [kataiBilinearSum_eq P hP]
    simp only [kataiDivisorSum, ← sum_sub_distrib, mul_sub]
  rw [heq]
  calc
    _ ≤ ∑ p ∈ P, ‖∑ m ∈ Icc 1 (N / p), a (p * m) * (g (p * m) - g p * g m)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ P, 2 * (N : ℝ) / (p : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hpR : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
      have hterm (m : ℕ) : ‖a (p * m) * (g (p * m) - g p * g m)‖ ≤
          if p ∣ m then (2 : ℝ) else 0 := by
        by_cases hpm : p ∣ m
        · rw [if_pos hpm, norm_mul]
          have hprod : ‖g p * g m‖ ≤ 1 := by
            rw [norm_mul]
            simpa only [one_mul] using mul_le_mul (hg p) (hg m) (norm_nonneg _) (by norm_num)
          have hd : ‖g (p * m) - g p * g m‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith [hg (p * m)])
          exact (mul_le_mul (ha _) hd (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
        · rw [if_neg hpm, hmul p m ((hP p hp).coprime_iff_not_dvd.mpr hpm), sub_self,
            mul_zero, norm_zero]
      calc
        _ ≤ ∑ m ∈ Icc 1 (N / p), ‖a (p * m) * (g (p * m) - g p * g m)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 (N / p), if p ∣ m then (2 : ℝ) else 0 := sum_le_sum (fun m _ => hterm m)
        _ = 2 * ∑ m ∈ Icc 1 (N / p), if p ∣ m then (1 : ℝ) else 0 := by
          simp only [mul_sum, mul_ite, mul_one, mul_zero]
        _ ≤ 2 * (((N / p : ℕ) : ℝ) / p) :=
          mul_le_mul_of_nonneg_left (sum_Icc_dvd_indicator_le (N / p) (hP p hp).pos) (by norm_num)
        _ ≤ 2 * (((N : ℝ) / p) / p) := by
          gcongr
          exact Nat.cast_div_le
        _ = _ := by ring
    _ = _ := by simp only [mul_sum, mul_one_div]

/-- A completely finite Katai inequality, uniform over every bounded
multiplicative weight. Its right-hand side contains only prime masses,
finite sample size, and actual prime-pair correlations of a. -/
theorem katai_finite_sq_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a g : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    (kataiPrimeMass P * ‖∑ n ∈ Icc 1 N, a n * g n‖) ^ 2 ≤
      6 * (N : ℝ) ^ 2 * kataiPrimeMass P +
      6 * (N : ℝ) * kataiPrimeMass P * P.card +
      12 * (N : ℝ) ^ 2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 +
      3 * (N : ℝ) * kataiPairError a P N := by
  let S := ∑ n ∈ Icc 1 N, a n * g n
  let V := kataiDivisorSum P a g N
  let U := kataiBilinearSum P a g N
  let E1 := (kataiPrimeMass P : ℂ) * S - V
  let E2 := V - U
  have hL : 0 ≤ kataiPrimeMass P := by unfold kataiPrimeMass; positivity
  have hH : 0 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
  have htri : kataiPrimeMass P * ‖S‖ ≤ ‖E1‖ + ‖E2‖ + ‖U‖ := by
    have heq : (kataiPrimeMass P : ℂ) * S = E1 + E2 + U := by dsimp [E1, E2]; ring
    calc
      _ = ‖(kataiPrimeMass P : ℂ) * S‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
      _ = ‖E1 + E2 + U‖ := by rw [heq]
      _ ≤ ‖E1 + E2‖ + ‖U‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
  have hsq : (kataiPrimeMass P * ‖S‖) ^ 2 ≤ (‖E1‖ + ‖E2‖ + ‖U‖) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr htri
  have hthree : (‖E1‖ + ‖E2‖ + ‖U‖) ^ 2 ≤ 3 * (‖E1‖ ^ 2 + ‖E2‖ ^ 2 + ‖U‖ ^ 2) := by
    nlinarith [sq_nonneg (‖E1‖ - ‖E2‖), sq_nonneg (‖E1‖ - ‖U‖), sq_nonneg (‖E2‖ - ‖U‖)]
  have h1 := katai_insertion_sq_bound P hP a g ha hg N
  have h2 := katai_multiplicative_replacement_bound P hP a g ha hg hmul N
  have h3 := katai_bilinear_sq_bound P hP a g ha hg N
  have h2sq : ‖E2‖ ^ 2 ≤ (2 * (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
  change (kataiPrimeMass P * ‖S‖) ^ 2 ≤ _
  change ‖E1‖ ^ 2 ≤ _ at h1
  change ‖U‖ ^ 2 ≤ _ at h3
  nlinarith

end LambertDigits.Averages

end ResiduePreparation_1

section ResiduePreparation_2

/-!
# Periodic weights and the base-power bridge

Bounded periodic weights are removed by a finite translation average and
Cauchy--Schwarz. The correlation input is taken along the full original
sequence, not assumed on the arithmetic subsequence whose limit is sought.
-/

open Finset Filter
open scoped Topology ComplexConjugate

namespace LambertDigits.Averages

set_option maxHeartbeats 800000

/-- Removing a fixed initial segment changes a bounded complex prefix sum
by at most twice the length of that segment. -/
theorem norm_sum_range_shift_sub_le (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (k N : ℕ) :
    ‖(∑ n ∈ range N, a (n + k)) - ∑ n ∈ range N, a n‖ ≤ 2 * k := by
  have hid : (∑ n ∈ range N, a (n + k)) - ∑ n ∈ range N, a n =
      (∑ n ∈ range k, a (n + N)) - ∑ n ∈ range k, a n := by
    have h₁ := sum_range_add a k N
    have h₂ := sum_range_add a N k
    rw [Nat.add_comm k N] at h₁
    simp_rw [Nat.add_comm]
    linear_combination h₂ - h₁
  rw [hid]
  calc
    _ ≤ ‖∑ n ∈ range k, a (n + N)‖ + ‖∑ n ∈ range k, a n‖ := norm_sub_le _ _
    _ ≤ (∑ n ∈ range k, ‖a (n + N)‖) + ∑ n ∈ range k, ‖a n‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _n ∈ range k, (1 : ℝ)) + ∑ _n ∈ range k, (1 : ℝ) :=
      add_le_add (sum_le_sum (fun n _ => ha _)) (sum_le_sum (fun n _ => ha n))
    _ = _ := by simp; ring

/-- A fixed translation has vanishing normalized boundary error. -/
theorem tendsto_cesaro_shift_sub_zero (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (k : ℕ) :
    Tendsto (fun N : ℕ =>
      ((∑ n ∈ range N, a (n + k)) - ∑ n ∈ range N, a n) / (N : ℂ))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 * k : ℝ))
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_range_shift_sub_le a ha k N)
    (Nat.cast_nonneg N)

/-- The normalized Gram majorant for a finite translation average. -/
noncomputable def translateGram (a : ℕ → ℂ) (q H N : ℕ) : ℝ :=
  ∑ j ∈ range H, ∑ k ∈ range H,
    ‖(∑ n ∈ range N, a (n + q * j) * conj (a (n + q * k))) / (N : ℂ)‖

/-- Cauchy--Schwarz for a translated average with arbitrary bounded weights. -/
theorem norm_weighted_translate_mean_sq_le (a w : ℕ → ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (q H : ℕ) {N : ℕ} (hN : 0 < N) :
    ‖(∑ n ∈ range N, w n * ∑ j ∈ range H, a (n + q * j)) / (N : ℂ)‖ ^ 2 ≤
      translateGram a q H N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcs := katai_norm_sum_sq_le (range N)
    (fun n => w n * ∑ j ∈ range H, a (n + q * j))
  simp only [card_range] at hcs
  have hb : (∑ n ∈ range N, ‖w n * ∑ j ∈ range H, a (n + q * j)‖ ^ 2) ≤
      ∑ n ∈ range N, ‖∑ j ∈ range H, a (n + q * j)‖ ^ 2 := by
    apply sum_le_sum
    intro n _
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
  have hg := katai_gram_bound (range N) (range H) (fun j n => a (n + q * j))
  have htot := hcs.trans (mul_le_mul_of_nonneg_left (hb.trans hg) hNR.le)
  rw [norm_div, Complex.norm_natCast, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hNR)).mpr
  convert htot using 1
  unfold translateGram
  simp only [norm_div, Complex.norm_natCast, ← sum_div]
  field_simp

/-- Pairwise asymptotic orthogonality gives the exact limiting finite Gram
majorant. The limit is taken with the translation count fixed. -/
theorem tendsto_translateGram (a : ℕ → ℂ) (q H : ℕ)
    (hcorr : ∀ j k : ℕ,
      Tendsto (fun N : ℕ =>
        (∑ n ∈ range N, a (n + q * j) * conj (a (n + q * k))) / (N : ℂ))
        atTop (𝓝 (if j = k then 1 else 0))) :
    Tendsto (translateGram a q H) atTop (𝓝 (H : ℝ)) := by
  have ht := tendsto_finsetSum (range H) (fun j _ =>
    tendsto_finsetSum (range H) (fun k _ => (hcorr j k).norm))
  have heq : (∑ j ∈ range H, ∑ k ∈ range H,
      ‖(if j = k then 1 else 0 : ℂ)‖) = (H : ℝ) := by
    simp only [apply_ite norm, norm_one, norm_zero]
    calc
      _ = ∑ _j ∈ range H, (1 : ℝ) := by
        apply sum_congr rfl
        intro j hj
        simp [hj]
      _ = _ := by simp
  rw [heq] at ht
  exact ht

/-- Periodic bounded weights do not obstruct cancellation when all distinct
full-sequence translation correlations vanish. This is the quantitative
averaging mechanism used for the arithmetic-progression normality bridge. -/
theorem tendsto_periodic_weighted_mean_zero (a w : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hw : ∀ n, ‖w n‖ ≤ 1) (q : ℕ)
    (hperiod : ∀ n j, w (n + q * j) = w n)
    (hcorr : ∀ j k : ℕ,
      Tendsto (fun N : ℕ =>
        (∑ n ∈ range N, a (n + q * j) * conj (a (n + q * k))) / (N : ℂ))
        atTop (𝓝 (if j = k then 1 else 0))) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, w n * a n) / (N : ℂ))
      atTop (𝓝 0) := by
  let A (N : ℕ) : ℂ := (∑ n ∈ range N, w n * a n) / (N : ℂ)
  let T (H N : ℕ) : ℂ :=
    (∑ n ∈ range N, w n * ∑ j ∈ range H, a (n + q * j)) / (N : ℂ)
  have hwa : ∀ n, ‖w n * a n‖ ≤ 1 := by
    intro n
    rw [norm_mul]
    exact (mul_le_mul (hw n) (ha n) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hdiff (H : ℕ) : Tendsto (fun N => T H N - (H : ℂ) * A N) atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (range H) (fun j _ =>
      tendsto_cesaro_shift_sub_zero (fun n => w n * a n) hwa (q * j))
    have heq (N : ℕ) : T H N - (H : ℂ) * A N =
        ∑ j ∈ range H,
          ((∑ n ∈ range N, w (n + q * j) * a (n + q * j)) -
            ∑ n ∈ range N, w n * a n) / (N : ℂ) := by
      simp only [hperiod, ← sum_div, sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul, A, T]
      rw [sum_comm]
      simp only [mul_sum]
      simp only [← mul_sum]
      ring
    simpa only [← heq, sum_const_zero] using ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H, hH⟩ := exists_nat_gt (4 / ε ^ 2)
  have hH0 : 0 < H := by
    have : (0 : ℝ) < H := lt_trans (by positivity : (0 : ℝ) < 4 / ε ^ 2) hH
    exact_mod_cast this
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH0
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast hH0.ne'
  have hsmall : (H : ℝ) / (H : ℝ) ^ 2 < (ε / 2) ^ 2 := by
    have hmul : 4 < (H : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hH
    apply (div_lt_iff₀ (sq_pos_of_pos hHR)).mpr
    nlinarith
  have hg := (tendsto_translateGram a q H hcorr).div_const ((H : ℝ) ^ 2)
  have hd := (hdiff H).div_const (H : ℂ)
  have hdeq (N : ℕ) : (T H N - (H : ℂ) * A N) / (H : ℂ) = T H N / H - A N := by
    field_simp
  simp only [hdeq, zero_div] at hd
  filter_upwards [hg.eventually (gt_mem_nhds hsmall),
      (Metric.tendsto_nhds.mp hd) (ε / 2) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with N hG hD hN
  rw [dist_zero_right] at hD ⊢
  have ht : ‖T H N / (H : ℂ)‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [norm_div, Complex.norm_natCast, div_pow]
    exact (div_le_div_of_nonneg_right
      (norm_weighted_translate_mean_sq_le a w hw q H (by omega : 0 < N))
      (sq_nonneg (H : ℝ))).trans_lt hG
  have ht' : ‖T H N / (H : ℂ)‖ < ε / 2 := by nlinarith [norm_nonneg (T H N / (H : ℂ))]
  change ‖A N‖ < ε
  have htri : ‖A N‖ ≤ ‖T H N / (H : ℂ) - A N‖ + ‖T H N / (H : ℂ)‖ := by
    simpa only [norm_sub_rev, add_comm] using norm_le_insert (T H N / (H : ℂ)) (A N)
  linarith

/-- A complete prefix of length qN is the union of N consecutive blocks
of q terms, with no omitted endpoints. -/
theorem sum_range_blocks (a : ℕ → ℂ) (q N : ℕ) :
    (∑ n ∈ range (q * N), a n) =
      ∑ m ∈ range N, ∑ r ∈ range q, a (q * m + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

/-- A bounded sequence whose Cesaro means tend to zero at every complete
q-block prefix has the same limit at every natural sample size. -/
theorem tendsto_cesaro_zero_of_block_prefixes (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) {q : ℕ} (hq : 0 < q)
    (ht : Tendsto (fun N : ℕ =>
      (∑ n ∈ range (q * N), a n) / (q * N : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / (N : ℂ)) atTop (𝓝 0) := by
  have hsub := (ht.norm).comp (Nat.tendsto_div_const_atTop hq.ne')
  have herr := tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)
  apply squeeze_zero_norm' ?_ (by simpa only [norm_zero, zero_add] using hsub.add herr)
  filter_upwards [eventually_ge_atTop q] with N hN
  have hN0 : 0 < N := hq.trans_le hN
  have hM0 : 0 < q * (N / q) := Nat.mul_pos hq ((Nat.le_div_iff_mul_le hq).mpr (by simpa using hN))
  have hMN : q * (N / q) ≤ N := Nat.mul_div_le N q
  have hid : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
  have hsum : (∑ n ∈ range N, a n) =
      (∑ n ∈ range (q * (N / q)), a n) +
        ∑ n ∈ range (N % q), a (q * (N / q) + n) := by
    conv_lhs => rw [hid]
    exact sum_range_add a _ _
  have htail : ‖∑ n ∈ range (N % q), a (q * (N / q) + n)‖ ≤ q := by
    calc
      _ ≤ ∑ n ∈ range (N % q), ‖a (q * (N / q) + n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ range (N % q), (1 : ℝ) := sum_le_sum (fun n _ => ha _)
      _ = (N % q : ℕ) := by simp
      _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt N hq).le
  rw [norm_div, Complex.norm_natCast]
  change _ ≤ ‖(∑ n ∈ range (q * (N / q)), a n) / (q * (N / q) : ℕ)‖ + (q : ℝ) / N
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ (‖∑ n ∈ range (q * (N / q)), a n‖ + q) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      rw [hsum]
      exact (norm_add_le _ _).trans (add_le_add le_rfl htail)
    _ = ‖∑ n ∈ range (q * (N / q)), a n‖ / (N : ℝ) + (q : ℝ) / N := add_div _ _ _
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_left (norm_nonneg _)
        (by exact_mod_cast hM0) (by exact_mod_cast hMN)

end LambertDigits.Averages

end ResiduePreparation_2
end Sequences_002

section Sequences_003

/-! # Arithmetic progressions of the actual Pisot torus orbit

This is the paper's Lemma for the companion orbit. Distinct integer
frequencies give full-orbit translation orthogonality. The periodic-weight theorem supplies the finite translation averaging and
Cauchy--Schwarz argument.
-/

noncomputable section

open Filter Finset
open scoped Topology Matrix ComplexConjugate

namespace LambertDigits.Pisot.Geometry

/-- The torus monomial is the scalar character of the actual power pairing. -/
theorem mFourier_powerOrbit_eq_phase (β t : ℝ) (q : ℕ)
    (a : Fin q → ℤ) (n : ℕ) :
    UnitAddTorus.mFourier a (torusPowerOrbit β t q n) =
      LambertDigits.Digits.Laws.phaseChar (β ^ n * t * integerPowerPairing β q a) := by
  change (∏ i : Fin q, fourier (a i)
    ((β ^ (n + i.val) * t : ℝ) : UnitAddCircle)) = _
  simp_rw [LambertDigits.Digits.Laws.fourier_unit_coe]
  rw [← LambertDigits.Digits.Laws.phaseChar_sum]
  congr 1
  rw [integerPowerPairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

/-- A time shift is exactly the corresponding transpose frequency action. -/
theorem mFourier_powerOrbit_shift {β : ℝ} (hβ : IsIntegral ℤ β) (t : ℝ)
    (a : Fin (pisotDegree β) → ℤ) (n k : ℕ) :
    UnitAddTorus.mFourier a (torusPowerOrbit β t (pisotDegree β) (n + k)) =
      UnitAddTorus.mFourier
        (((companionMatrix (minpoly ℤ β))ᵀ) ^ k *ᵥ a)
        (torusPowerOrbit β t (pisotDegree β) n) := by
  let A : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℤ :=
    (companionMatrix (minpoly ℤ β))ᵀ
  have hpair : integerPowerPairing β (pisotDegree β) (A ^ k *ᵥ a) =
        β ^ k * integerPowerPairing β (pisotDegree β) a :=
    integerPowerPairing_companionTranspose_pow hβ a k
  have hscalar : β ^ (n + k) * t * integerPowerPairing β (pisotDegree β) a =
      β ^ n * t * integerPowerPairing β (pisotDegree β) (A ^ k *ᵥ a) := by
    rw [hpair, pow_add]
    ring
  exact (mFourier_powerOrbit_eq_phase β t (pisotDegree β) a (n + k)).trans
    ((congrArg LambertDigits.Digits.Laws.phaseChar hscalar).trans
      (mFourier_powerOrbit_eq_phase β t (pisotDegree β) (A ^ k *ᵥ a) n).symm)

/-- Full-orbit translation correlations have the exact Kronecker-delta limit. -/
theorem tendsto_powerOrbit_translation_correlation {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    (a : Fin (pisotDegree β) → ℤ) (ha : a ≠ 0) (r s : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N,
        UnitAddTorus.mFourier a (torusPowerOrbit β t (pisotDegree β) (n + r)) *
          conj (UnitAddTorus.mFourier a
            (torusPowerOrbit β t (pisotDegree β) (n + s)))) / (N : ℂ))
      atTop (𝓝 (if r = s then 1 else 0)) := by
  let A : Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℤ :=
    (companionMatrix (minpoly ℤ β))ᵀ
  have hinj : Function.Injective (fun n : ℕ => A ^ n *ᵥ a) :=
    companionTranspose_frequencyOrbit_injective hβ a ha
  have hfreq : A ^ r *ᵥ a - A ^ s *ᵥ a = 0 ↔ r = s :=
    sub_eq_zero.trans hinj.eq_iff
  have heq (n : ℕ) :
      UnitAddTorus.mFourier a (torusPowerOrbit β t (pisotDegree β) (n + r)) *
        conj (UnitAddTorus.mFourier a
          (torusPowerOrbit β t (pisotDegree β) (n + s))) =
      UnitAddTorus.mFourier (A ^ r *ᵥ a - A ^ s *ᵥ a)
        (torusPowerOrbit β t (pisotDegree β) n) := by
    have hr : UnitAddTorus.mFourier a
        (torusPowerOrbit β t (pisotDegree β) (n + r)) =
        UnitAddTorus.mFourier (A ^ r *ᵥ a)
          (torusPowerOrbit β t (pisotDegree β) n) :=
      mFourier_powerOrbit_shift hβ.2.1 t a n r
    have hs : UnitAddTorus.mFourier a
        (torusPowerOrbit β t (pisotDegree β) (n + s)) =
        UnitAddTorus.mFourier (A ^ s *ᵥ a)
          (torusPowerOrbit β t (pisotDegree β) n) :=
      mFourier_powerOrbit_shift hβ.2.1 t a n s
    rw [hr, hs]
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
  have hlimit := hHaar (UnitAddTorus.mFourier (A ^ r *ᵥ a - A ^ s *ᵥ a))
  rw [LambertDigits.Averages.jointTorusHaar_integral_mFourier] at hlimit
  simp only [hfreq] at hlimit
  simpa only [LambertDigits.Averages.jointTorusCesaro, ← heq] using hlimit

/-- The existing finite-translation theorem removes every bounded periodic
weight, also after any fixed shift of the actual Pisot orbit. -/
theorem tendsto_powerOrbit_periodic_weighted_mFourier_zero {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    (a : Fin (pisotDegree β) → ℤ) (ha : a ≠ 0)
    {h : ℕ} (hh : 0 < h) (r : ℕ) (w : ℕ → ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (hperiod : ∀ n j, w (n + h * j) = w n) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, w n * UnitAddTorus.mFourier a
        (torusPowerOrbit β t (pisotDegree β) (n + r))) / (N : ℂ))
      atTop (𝓝 0) := by
  refine LambertDigits.Averages.tendsto_periodic_weighted_mean_zero
    (fun n => UnitAddTorus.mFourier a
      (torusPowerOrbit β t (pisotDegree β) (n + r))) w ?_ hw h hperiod ?_
  · intro n
    simp only [mFourier_powerOrbit_eq_phase, LambertDigits.Digits.Laws.norm_phaseChar, le_refl]
  · intro j k
    have hiff : h * j + r = h * k + r ↔ j = k := by
      constructor
      · intro he
        exact mul_left_cancel₀ hh.ne' (Nat.add_right_cancel he)
      · intro he
        rw [he]
    simpa only [Nat.add_assoc, hiff] using
      tendsto_powerOrbit_translation_correlation hβ hHaar a ha (h * j + r) (h * k + r)

/-- Reindexing a complete prefix uses the existing whole-block identity. -/
theorem sum_range_period_indicator {h : ℕ} (hh : 0 < h)
    (a : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (h * N), if n % h = 0 then a n else 0) =
      ∑ n ∈ Finset.range N, a (h * n) := by
  rw [LambertDigits.Averages.sum_range_blocks]
  apply Finset.sum_congr rfl
  intro n _
  calc
    (∑ r ∈ Finset.range h, if (h * n + r) % h = 0 then a (h * n + r) else 0) =
        ∑ r ∈ Finset.range h, if r = 0 then a (h * n + r) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mod, zero_mul,
        zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    _ = a (h * n) := by simp [hh]

/-- The actual scalar Fourier averages vanish on every arithmetic progression. -/
theorem tendsto_powerOrbit_mFourier_progression {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    (a : Fin (pisotDegree β) → ℤ) (ha : a ≠ 0)
    {h : ℕ} (hh : 0 < h) (r : ℕ) :
    Tendsto (fun N : ℕ => LambertDigits.Averages.jointTorusCesaro
      (fun n => torusPowerOrbit β t (pisotDegree β) (h * n + r))
      (UnitAddTorus.mFourier a) N) atTop (𝓝 0) := by
  let w (n : ℕ) : ℂ := if n % h = 0 then 1 else 0
  have hw : ∀ n, ‖w n‖ ≤ 1 := by
    intro n
    dsimp [w]
    split_ifs <;> simp
  have hp : ∀ n j, w (n + h * j) = w n := by
    intro n j
    simp [w, Nat.add_mod]
  have hmul : Tendsto (fun N : ℕ => h * N) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop K] with N hN
    exact hN.trans (by nlinarith : N ≤ h * N)
  have ht := (tendsto_powerOrbit_periodic_weighted_mFourier_zero
    hβ hHaar a ha hh r w hw hp).comp hmul
  have ht' : Tendsto (fun N : ℕ =>
      (h : ℂ) * ((∑ n ∈ Finset.range (h * N), w n * UnitAddTorus.mFourier a
        (torusPowerOrbit β t (pisotDegree β) (n + r))) / (h * N : ℕ)))
        atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ht.const_mul (h : ℂ)
  have heq (N : ℕ) :
      (h : ℂ) * ((∑ n ∈ Finset.range (h * N), w n * UnitAddTorus.mFourier a
        (torusPowerOrbit β t (pisotDegree β) (n + r))) / (h * N : ℕ)) =
      LambertDigits.Averages.jointTorusCesaro
        (fun n => torusPowerOrbit β t (pisotDegree β) (h * n + r))
        (UnitAddTorus.mFourier a) N := by
    simp only [w, ite_mul, one_mul, zero_mul, LambertDigits.Averages.jointTorusCesaro]
    rw [sum_range_period_indicator hh, Nat.cast_mul]
    by_cases hN : N = 0
    · subst N
      simp
    · have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp [hhC]
  simpa only [heq] using ht'

/-- Lemma: every positive-step, arbitrarily shifted progression of the
paper's Haar-generic Pisot power orbit is Haar-generic.
-/
theorem haarGeneric_torusPowerOrbit_progression {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    {h : ℕ} (hh : 0 < h) (r : ℕ) :
    HaarGeneric (fun n => torusPowerOrbit β t (pisotDegree β) (h * n + r)) := by
  apply (haarGeneric_iff_fourier _).mpr
  intro a ha
  exact tendsto_powerOrbit_mFourier_progression hβ hHaar a ha hh r

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.mFourier_powerOrbit_shift
#print axioms LambertDigits.Pisot.Geometry.tendsto_powerOrbit_translation_correlation
#print axioms LambertDigits.Pisot.Geometry.tendsto_powerOrbit_periodic_weighted_mFourier_zero
#print axioms LambertDigits.Pisot.Geometry.tendsto_powerOrbit_mFourier_progression
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_progression
end
end Sequences_003

section Sequences_004

/-!
# Addition of periodic torus sequences

This is the periodic part of the thin-perturbation argument. The original
sequence is the actual Pisot power orbit. No converse for arbitrary
sequences is asserted: the paper's converse will apply this forward result
to a second genuine orbit and subtract its periodic approximants.
-/

noncomputable section

open Filter Finset
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- Multiplicativity in the point variable, as opposed to the existing
`mFourier_add`, which adds the frequency variables. -/
theorem mFourier_point_add {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (x y : UnitAddTorus ι) :
    UnitAddTorus.mFourier a (x + y) =
      UnitAddTorus.mFourier a x * UnitAddTorus.mFourier a y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply,
    fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
    Finset.prod_mul_distrib]

/-- A periodic torus perturbation preserves Haar genericity of the actual
Pisot orbit. The period is any positive natural number. -/
theorem haarGeneric_torusPowerOrbit_add_periodic {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    {h : ℕ} (hh : 0 < h)
    (p : ℕ → UnitAddTorus (Fin (pisotDegree β)))
    (hp : Function.Periodic p h) :
    HaarGeneric (fun n => torusPowerOrbit β t (pisotDegree β) n + p n) := by
  apply (haarGeneric_iff_fourier _).mpr
  intro a ha
  let w : ℕ → ℂ := fun n => UnitAddTorus.mFourier a (p n)
  have hw : ∀ n, ‖w n‖ ≤ 1 := by
    intro n
    calc
      ‖w n‖ ≤ ‖UnitAddTorus.mFourier a‖ :=
        (UnitAddTorus.mFourier a).norm_coe_le_norm (p n)
      _ = 1 := UnitAddTorus.mFourier_norm
  have hwperiod : ∀ n j, w (n + h * j) = w n := by
    intro n j
    have hpj : p (n + h * j) = p n := by
      simpa only [Nat.cast_id, Nat.mul_comm] using hp.nat_mul j n
    exact congrArg (UnitAddTorus.mFourier a) hpj
  have ht := tendsto_powerOrbit_periodic_weighted_mFourier_zero
    hβ hHaar a ha hh 0 w hw hwperiod
  simpa only [LambertDigits.Averages.jointTorusCesaro, mFourier_point_add,
    Nat.add_zero, w, mul_comm] using ht

/-- The same forward result for subtraction; this does not infer genericity
of an arbitrary starting sequence from that of its perturbation. -/
theorem haarGeneric_torusPowerOrbit_sub_periodic {β t : ℝ}
    (hβ : IsPisot β)
    (hHaar : HaarGeneric (torusPowerOrbit β t (pisotDegree β)))
    {h : ℕ} (hh : 0 < h)
    (p : ℕ → UnitAddTorus (Fin (pisotDegree β)))
    (hp : Function.Periodic p h) :
    HaarGeneric (fun n => torusPowerOrbit β t (pisotDegree β) n - p n) := by
  have hpneg : Function.Periodic (fun n => -p n) h := by
    intro n
    exact congrArg Neg.neg (hp n)
  simpa only [sub_eq_add_neg] using
    haarGeneric_torusPowerOrbit_add_periodic hβ hHaar hh (fun n => -p n) hpneg

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.mFourier_point_add
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_add_periodic
#print axioms LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_sub_periodic
end
end Sequences_004
