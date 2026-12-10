import LambertDigits.Arithmetic.Model.DivisorDensityBasis.MultiplicationTableMean
import LambertDigits.Arithmetic.Model.DivisorDensityBasis.DensityBasic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric

/-!
# Finite CRT moments for the multiplication-table argument

Valuations are truncated by taking the gcd with a prime power. In particular,
the zero residue has the maximal truncated valuation, as required for an
exact average over a complete period.
-/

open Finset
open Classical
open ArithmeticFunction
open PrimeGapNormality.Prime

namespace LambertDigits.Averages.Ordinary

noncomputable section

/-- A bounded prime valuation that also handles the zero residue correctly. -/
def truncatedValuation (p K n : ℕ) : ℕ := (Nat.gcd n (p ^ K)).factorization p

/-- The truncation is bounded by its prescribed exponent. -/
theorem truncatedValuation_le {p : ℕ} (hp : p.Prime) (K n : ℕ) :
    truncatedValuation p K n ≤ K := by
  have h := (Nat.factorization_le_iff_dvd
    (Nat.gcd_ne_zero_right (pow_ne_zero K hp.ne_zero))
    (pow_ne_zero K hp.ne_zero)).mpr (Nat.gcd_dvd_right n (p ^ K))
  have hh := h p
  simpa [truncatedValuation, hp.factorization_pow] using hh

/-- Every tail up to the truncation is exactly a divisibility event. -/
theorem le_truncatedValuation_iff {p : ℕ} (hp : p.Prime) {K a : ℕ}
    (ha : a ≤ K) (n : ℕ) :
    a ≤ truncatedValuation p K n ↔ p ^ a ∣ n := by
  rw [truncatedValuation, ← hp.pow_dvd_iff_le_factorization
    (Nat.gcd_ne_zero_right (pow_ne_zero K hp.ne_zero)), Nat.dvd_gcd_iff]
  simp only [Nat.pow_dvd_pow p ha, and_true]

/-- Reducing modulo the prime-power period preserves the truncated valuation. -/
theorem truncatedValuation_mod (p K n : ℕ) :
    truncatedValuation p K (n % p ^ K) = truncatedValuation p K n := by
  unfold truncatedValuation
  rw [← Nat.gcd_rec, Nat.gcd_comm]

private theorem uniformMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem uniformMean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  simp only [uniformMean, sum_add_distrib, add_div]

private theorem uniformMean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x - g x) = uniformMean f - uniformMean g := by
  simp only [uniformMean, sum_sub_distrib, sub_div]

private theorem uniformMean_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformMean (fun x => c * f x) = c * uniformMean f := by
  simp only [uniformMean, ← mul_sum, mul_div_assoc]

/-- Uniform residues and a natural range give exactly the same finite mean. -/
theorem uniformMean_zmod_eq_range {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    uniformMean (fun x : ZMod Q => f x.val) = (∑ n ∈ range Q, f n) / Q := by
  rw [uniformMean, ZMod.card]
  congr 1
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ Q => exact Fin.sum_univ_eq_sum_range f (Q + 1)

private theorem mean_indicator_dvd {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d) (hdQ : d ∣ Q) :
    ((∑ n ∈ range Q, if d ∣ n then (1 : ℝ) else 0) / Q) = 1 / d := by
  rw [mean_range_eq_of_dvd_period hd hQ hdQ
    (fun n => if d ∣ n then (1 : ℝ) else 0)
    (fun n => by
      have heq : d ∣ n + d ↔ d ∣ n := (Nat.dvd_add_iff_left (dvd_refl d)).symm
      simp only [heq])]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro n hn hn0
    have hnlt : n < d := mem_range.mp hn
    have hnd : ¬ d ∣ n := by
      intro h
      exact Nat.not_le_of_lt hnlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
    simp [hnd]
  · intro h
    exact (h (mem_range.mpr hd)).elim

/-- Exact geometric tails on a complete prime-power period. -/
theorem uniformMean_truncated_tail {p : ℕ} (hp : p.Prime) {K a : ℕ}
    [NeZero (p ^ K)] (ha : a ≤ K) :
    uniformMean (fun x : ZMod (p ^ K) =>
      if p ^ a ∣ x.val then (1 : ℝ) else 0) = 1 / (p : ℝ) ^ a := by
  rw [uniformMean_zmod_eq_range (Q := p ^ K)
    (fun n : ℕ => if p ^ a ∣ n then (1 : ℝ) else 0)]
  simpa only [Nat.cast_pow] using
    mean_indicator_dvd (pow_pos hp.pos K) (pow_pos hp.pos a) (Nat.pow_dvd_pow p ha)

private theorem pow_eq_one_add_tail_sum (z : ℝ) {v K : ℕ} (hv : v ≤ K) :
    z ^ v = 1 + (z - 1) * ∑ a ∈ range K, z ^ a * (if a < v then 1 else 0) := by
  have hfilter : (range K).filter (fun a => a < v) = range v := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hfilter]
  nlinarith [geom_sum_mul z v]

/-- The upper Rankin moment is bounded by one elementary local Euler factor. -/
theorem uniformMean_upper_rankin_local {p : ℕ} (hp : p.Prime) (K : ℕ) [NeZero (p ^ K)] :
    uniformMean (fun x : ZMod (p ^ K) =>
      (3 / 2 : ℝ) ^ truncatedValuation p K x.val) ≤ 1 + 1 / (2 * (p : ℝ) - 3) := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hform (x : ZMod (p ^ K)) :
      (3 / 2 : ℝ) ^ truncatedValuation p K x.val =
        1 + (1 / 2 : ℝ) * ∑ a ∈ range K,
          (3 / 2 : ℝ) ^ a * (if p ^ (a + 1) ∣ x.val then 1 else 0) := by
    rw [pow_eq_one_add_tail_sum (3 / 2 : ℝ) (truncatedValuation_le hp K x.val)]
    norm_num only
    congr 2
    apply sum_congr rfl
    intro a ha
    have haa : a + 1 ≤ K := by simpa using mem_range.mp ha
    simp only [show a < truncatedValuation p K x.val ↔ p ^ (a + 1) ∣ x.val from
      (Nat.lt_iff_add_one_le).trans (le_truncatedValuation_iff hp haa x.val)]
  have hmean :
      uniformMean (fun x : ZMod (p ^ K) =>
        (3 / 2 : ℝ) ^ truncatedValuation p K x.val) =
      1 + (1 / 2 : ℝ) * ∑ a ∈ range K, (3 / 2 : ℝ) ^ a / (p : ℝ) ^ (a + 1) := by
    simp_rw [hform]
    rw [uniformMean_add, uniformMean_const, uniformMean_const_mul, uniformMean_sum]
    congr 2
    apply sum_congr rfl
    intro a ha
    rw [uniformMean_const_mul, uniformMean_truncated_tail hp (mem_range.mp ha)]
    simp [div_eq_mul_inv, pow_succ, mul_assoc, mul_comm]
  have hq0 : 0 ≤ (3 / 2 : ℝ) / p := by positivity
  have hq1 : (3 / 2 : ℝ) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  have hgeom : (∑ a ∈ range K, ((3 / 2 : ℝ) / p) ^ a) ≤
      1 / (1 - (3 / 2 : ℝ) / p) := by
    rw [le_div_iff₀ (sub_pos.mpr hq1)]
    have h := geom_sum_mul_neg ((3 / 2 : ℝ) / p) K
    linarith [pow_nonneg hq0 K]
  have hsum : (∑ a ∈ range K, (3 / 2 : ℝ) ^ a / (p : ℝ) ^ (a + 1)) =
      (1 / (p : ℝ)) * ∑ a ∈ range K, ((3 / 2 : ℝ) / p) ^ a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [div_pow, pow_succ]
    simp only [div_pow]
    ring
  rw [hmean, hsum]
  calc
    1 + (1 / 2 : ℝ) * ((1 / (p : ℝ)) * ∑ a ∈ range K, ((3 / 2 : ℝ) / p) ^ a) ≤
        1 + (1 / 2 : ℝ) * ((1 / (p : ℝ)) * (1 / (1 - (3 / 2 : ℝ) / p))) := by
      gcongr
    _ = 1 + 1 / (2 * (p : ℝ) - 3) := by
      have hden : 2 * (p : ℝ) - 3 ≠ 0 := by linarith
      field_simp

private theorem lower_rankin_pointwise {p : ℕ} (hp : p.Prime) {K a : ℕ}
    (ha : a < K) (n : ℕ) :
    (if p ^ a ∣ n then (3 / 4 : ℝ) ^ truncatedValuation p K n else 0) ≤
      (3 / 4 : ℝ) ^ a * ((if p ^ a ∣ n then 1 else 0) -
        (1 / 4 : ℝ) * (if p ^ (a + 1) ∣ n then 1 else 0)) := by
  by_cases hdiv : p ^ a ∣ n
  · have hva := (le_truncatedValuation_iff hp ha.le n).mpr hdiv
    by_cases hnext : p ^ (a + 1) ∣ n
    · have hvnext := (le_truncatedValuation_iff hp ha n).mpr hnext
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) ≤ 1) hvnext
      simp only [if_pos hdiv, if_pos hnext, mul_one] at *
      rw [pow_succ] at hpow
      nlinarith
    · have hvnext : ¬ a + 1 ≤ truncatedValuation p K n := by
        simpa only [le_truncatedValuation_iff hp ha n] using hnext
      have hv : truncatedValuation p K n = a := by omega
      simp [hdiv, hnext, hv]
  · have hnext : ¬ p ^ (a + 1) ∣ n := fun h =>
      hdiv ((Nat.pow_dvd_pow p (Nat.le_succ a)).trans h)
    simp [hdiv, hnext]

/-- The lower Rankin moment with a prescribed prime-power divisor. -/
theorem uniformMean_lower_rankin_local {p : ℕ} (hp : p.Prime) {K a : ℕ}
    [NeZero (p ^ K)] (ha : a < K) :
    uniformMean (fun x : ZMod (p ^ K) =>
      if p ^ a ∣ x.val then (3 / 4 : ℝ) ^ truncatedValuation p K x.val else 0) ≤
      ((3 / 4 : ℝ) ^ a / (p : ℝ) ^ a) * (1 - 1 / (4 * (p : ℝ))) := by
  have h := uniformMean_mono (fun x : ZMod (p ^ K) => lower_rankin_pointwise hp ha x.val)
  rw [uniformMean_const_mul, uniformMean_sub, uniformMean_const_mul,
    uniformMean_truncated_tail hp ha.le, uniformMean_truncated_tail hp ha] at h
  convert h using 1
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [pow_succ]
  field_simp

/-- The prime coordinates in the finite multiplication-table model. -/
abbrev TablePrime (D : ℕ) := ↥D.primesLE

theorem TablePrime.prime {D : ℕ} (p : TablePrime D) : p.val.Prime :=
  (Nat.mem_primesLE.mp p.property).2

/-- Every prime-power coordinate has nonzero modulus. -/
instance tablePrimePower_neZero (D : ℕ) (p : TablePrime D) : NeZero (p.val ^ D) :=
  ⟨pow_ne_zero D p.prime.ne_zero⟩

/-- A common finite period with room for one further prime factor after every divisor. -/
def tableModulus (D : ℕ) : ℕ := ∏ p : TablePrime D, p.val ^ D

theorem tableModulus_pos (D : ℕ) : 0 < tableModulus D :=
  prod_pos fun p _ => pow_pos p.prime.pos D

instance tableModulus_neZero (D : ℕ) : NeZero (tableModulus D) :=
  ⟨(tableModulus_pos D).ne'⟩

/-- Prime-power coordinate moduli are pairwise coprime. -/
theorem tableModuli_pairwise (D : ℕ) :
    Pairwise (fun p q : TablePrime D => Nat.Coprime (p.val ^ D) (q.val ^ D)) := by
  intro p q hpq
  have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  exact ((Nat.coprime_primes p.prime q.prime).mpr hne).pow D D

/-- The Chinese remainder identification of the finite model. -/
def tableCRT (D : ℕ) : ZMod (tableModulus D) ≃+*
    (∀ p : TablePrime D, ZMod (p.val ^ D)) :=
  ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ D) (tableModuli_pairwise D)

/-- The CRT coordinate is the natural residue modulo its prime power. -/
theorem tableCRT_val (D : ℕ) (n : ZMod (tableModulus D)) (p : TablePrime D) :
    (tableCRT D n p).val = n.val % p.val ^ D := by
  have h := congrFun (map_natCast (tableCRT D) n.val) p
  have hcast : tableCRT D n p = (n.val : ZMod (p.val ^ D)) := by
    simpa only [ZMod.natCast_zmod_val, Pi.natCast_apply] using h
  rw [hcast, ZMod.val_natCast]

/-- Total truncated small-prime multiplicity on the finite period. -/
def tableMultiplicity (D n : ℕ) : ℕ :=
  ∑ p : TablePrime D, truncatedValuation p.val D n

/-- Exponentiation turns the total multiplicity into a product of local observables. -/
theorem tableMultiplicity_pow (D : ℕ) (z : ℝ) (n : ZMod (tableModulus D)) :
    z ^ tableMultiplicity D n.val =
      ∏ p : TablePrime D, z ^ truncatedValuation p.val D (tableCRT D n p).val := by
  rw [tableMultiplicity, ← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro p hp
  rw [tableCRT_val, truncatedValuation_mod]

/-- The upper Rankin moment factors into its local Euler factors. -/
theorem uniformMean_upper_rankin (D : ℕ) :
    uniformMean (fun n : ZMod (tableModulus D) =>
      (3 / 2 : ℝ) ^ tableMultiplicity D n.val) ≤
      ∏ p ∈ D.primesLE, (1 + 1 / (2 * (p : ℝ) - 3)) := by
  have : NeZero (∏ p : TablePrime D, p.val ^ D) := tableModulus_neZero D
  simp_rw [tableMultiplicity_pow]
  change uniformMean (fun n : ZMod (∏ p : TablePrime D, p.val ^ D) =>
      ∏ p : TablePrime D, (3 / 2 : ℝ) ^ truncatedValuation p.val D
        (ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ D) (tableModuli_pairwise D) n p).val)
    ≤ _
  rw [uniformMean_crt_prod (fun p : TablePrime D => p.val ^ D) (tableModuli_pairwise D)
    (fun (p : TablePrime D) (x : ZMod (p.val ^ D)) =>
      (3 / 2 : ℝ) ^ truncatedValuation p.val D x.val)]
  calc
    (∏ p : TablePrime D, uniformMean (fun x : ZMod (p.val ^ D) =>
        (3 / 2 : ℝ) ^ truncatedValuation p.val D x.val)) ≤
        ∏ p : TablePrime D, (1 + 1 / (2 * (p.val : ℝ) - 3)) := by
      apply prod_le_prod₀
      · intro p hp
        exact uniformMean_nonneg _ fun _ => pow_nonneg (by norm_num) _
      · intro p hp
        exact uniformMean_upper_rankin_local p.prime D
    _ = ∏ p ∈ D.primesLE, (1 + 1 / (2 * (p : ℝ) - 3)) :=
      prod_coe_sort D.primesLE (fun p : ℕ => (1 + 1 / (2 * (p : ℝ) - 3)))

private theorem primeFactors_subset_table {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D) :
    d.primeFactors ⊆ D.primesLE := by
  intro p hp
  exact Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_primeFactors hp)).trans hdD,
      Nat.prime_of_mem_primeFactors hp⟩

private theorem factorization_zero_of_not_mem {d p : ℕ} (hp : p ∉ d.primeFactors) :
    d.factorization p = 0 := by
  by_contra h
  exact hp (Finsupp.mem_support_iff.mpr h)

/-- Factorization can be summed over the fixed larger prime family. -/
theorem table_factorization_sum {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D) :
    (∑ p : TablePrime D, d.factorization p.val) = cardFactors d := by
  rw [sum_coe_sort, cardFactors_eq_sum_factorization, Finsupp.sum]
  exact (sum_subset (primeFactors_subset_table hd0 hdD)
    (fun p hp hnot => factorization_zero_of_not_mem hnot)).symm

/-- The same larger family gives the exact prime-power factorization. -/
theorem table_factorization_product {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D) :
    (∏ p : TablePrime D, p.val ^ d.factorization p.val) = d := by
  rw [prod_coe_sort D.primesLE (fun p : ℕ => p ^ d.factorization p)]
  calc
    (∏ p ∈ D.primesLE, p ^ d.factorization p) =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      exact (prod_subset (primeFactors_subset_table hd0 hdD)
        (fun p hp hnot => by rw [factorization_zero_of_not_mem hnot, pow_zero])).symm
    _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm

/-- Every positive integer at most `D` divides the finite CRT period. -/
theorem dvd_tableModulus {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D) :
    d ∣ tableModulus D := by
  rw [← table_factorization_product hd0 hdD, tableModulus]
  apply prod_dvd_prod_of_dvd
  intro p hp
  exact Nat.pow_dvd_pow p.val ((Nat.factorization_lt p.val hd0).le.trans hdD)

/-- The period defining the exact octave density divides the CRT period. -/
theorem lcmUpto_dvd_tableModulus (D : ℕ) : Nat.lcmUpto D ∣ tableModulus D := by
  rw [Nat.lcmUpto]
  apply Finset.lcm_dvd
  intro d hd
  exact dvd_tableModulus (Nat.ne_of_gt (mem_Icc.mp hd).1) (mem_Icc.mp hd).2

/-- Divisibility by a fixed divisor is exactly the conjunction of its local conditions. -/
theorem table_divisibility_iff {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D) (n : ℕ) :
    d ∣ n ↔ ∀ p : TablePrime D, p.val ^ d.factorization p.val ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [← Nat.factorization_le_iff_dvd hd0 hn, Finsupp.le_def]
  constructor
  · intro h p
    exact (p.prime.pow_dvd_iff_le_factorization hn).mpr (h p.val)
  · intro h p
    by_cases hp : p ∈ D.primesLE
    · exact ((Nat.mem_primesLE.mp hp).2.pow_dvd_iff_le_factorization hn).mp (h ⟨p, hp⟩)
    · have hnot : p ∉ d.primeFactors := fun hh => hp (primeFactors_subset_table hd0 hdD hh)
      rw [factorization_zero_of_not_mem hnot]
      exact Nat.zero_le _

private theorem table_local_divisibility_iff {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D)
    (n : ZMod (tableModulus D)) :
    (∀ p : TablePrime D, p.val ^ d.factorization p.val ∣ (tableCRT D n p).val) ↔ d ∣ n.val := by
  rw [table_divisibility_iff hd0 hdD]
  apply forall_congr'
  intro p
  rw [tableCRT_val]
  exact Nat.dvd_mod_iff (Nat.pow_dvd_pow p.val ((Nat.factorization_lt p.val hd0).le.trans hdD))

/-- The lower Rankin observable also factors over the independent prime coordinates. -/
theorem table_lower_observable {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D)
    (n : ZMod (tableModulus D)) :
    (if d ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0) =
      ∏ p : TablePrime D,
        if p.val ^ d.factorization p.val ∣ (tableCRT D n p).val then
          (3 / 4 : ℝ) ^ truncatedValuation p.val D (tableCRT D n p).val else 0 := by
  classical
  rw [Fintype.prod_ite_zero]
  simp only [table_local_divisibility_iff hd0 hdD n]
  rw [tableMultiplicity_pow]

/-- The exact conditional lower Rankin estimate on the complete CRT period. -/
theorem uniformMean_lower_rankin {d D : ℕ} (hd0 : d ≠ 0) (hdD : d ≤ D) :
    uniformMean (fun n : ZMod (tableModulus D) =>
      if d ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0) ≤
      (omegaWeight d / d) * ∏ p ∈ D.primesLE, (1 - 1 / (4 * (p : ℝ))) := by
  classical
  have : NeZero (∏ p : TablePrime D, p.val ^ D) := tableModulus_neZero D
  simp_rw [table_lower_observable hd0 hdD]
  change uniformMean (fun n : ZMod (∏ p : TablePrime D, p.val ^ D) =>
      ∏ p : TablePrime D,
        if p.val ^ d.factorization p.val ∣
          (ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ D) (tableModuli_pairwise D) n p).val
        then (3 / 4 : ℝ) ^ truncatedValuation p.val D
          (ZMod.prodEquivPi (fun p : TablePrime D => p.val ^ D) (tableModuli_pairwise D) n p).val
        else 0) ≤ _
  rw [uniformMean_crt_prod (fun p : TablePrime D => p.val ^ D) (tableModuli_pairwise D)
    (fun (p : TablePrime D) (x : ZMod (p.val ^ D)) =>
      if p.val ^ d.factorization p.val ∣ x.val then
        (3 / 4 : ℝ) ^ truncatedValuation p.val D x.val else 0)]
  calc
    (∏ p : TablePrime D, uniformMean (fun x : ZMod (p.val ^ D) =>
        if p.val ^ d.factorization p.val ∣ x.val then
          (3 / 4 : ℝ) ^ truncatedValuation p.val D x.val else 0)) ≤
        ∏ p : TablePrime D, (((3 / 4 : ℝ) ^ d.factorization p.val / (p.val : ℝ) ^
          d.factorization p.val) * (1 - 1 / (4 * (p.val : ℝ)))) := by
      apply prod_le_prod₀
      · intro p hp
        apply uniformMean_nonneg
        intro x
        split_ifs <;> positivity
      · intro p hp
        exact uniformMean_lower_rankin_local p.prime ((Nat.factorization_lt p.val hd0).trans_le hdD)
    _ = (omegaWeight d / d) * ∏ p ∈ D.primesLE, (1 - 1 / (4 * (p : ℝ))) := by
      rw [prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum,
        table_factorization_sum hd0 hdD]
      have hden : (∏ p : TablePrime D, (p.val : ℝ) ^ d.factorization p.val) = (d : ℝ) := by
        exact_mod_cast table_factorization_product hd0 hdD
      rw [hden, prod_coe_sort D.primesLE (fun p : ℕ => (1 - 1 / (4 * (p : ℝ))))]
      rfl

/-- The octave indicator has exactly its defining density in the CRT model. -/
theorem uniformMean_octaveHit (D : ℕ) :
    uniformMean (fun n : ZMod (tableModulus D) => if octaveHit D n.val then (1 : ℝ) else 0) =
      octaveDensity D := by
  classical
  rw [uniformMean_zmod_eq_range (fun n : ℕ => if octaveHit D n then (1 : ℝ) else 0)]
  exact octaveDensity_eq_mean_of_period_dvd (tableModulus_pos D) (lcmUpto_dvd_tableModulus D)

private theorem upper_rankin_one_le {K : ℝ} {v : ℕ} (hv : K ≤ v) :
    1 ≤ Real.exp (-K * Real.log (3 / 2)) * (3 / 2 : ℝ) ^ v := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add,
    Real.one_le_exp_iff]
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)
  nlinarith

private theorem lower_rankin_one_le {K : ℝ} {v : ℕ} (hv : (v : ℝ) ≤ K) :
    1 ≤ Real.exp (-K * Real.log (3 / 4)) * (3 / 4 : ℝ) ^ v := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add,
    Real.one_le_exp_iff]
  have hlog := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≤ 1)
  nlinarith

/-- The two Rankin bounds cover the octave event on one complete finite period. -/
theorem octaveDensity_le_rankin (D : ℕ) (K : ℝ) :
    octaveDensity D ≤
      Real.exp (-K * Real.log (3 / 2)) *
        (∏ p ∈ D.primesLE, (1 + 1 / (2 * (p : ℝ) - 3))) +
      Real.exp (-K * Real.log (3 / 4)) *
        (∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) *
          (∏ p ∈ D.primesLE, (1 - 1 / (4 * (p : ℝ)))) := by
  have hpoint (n : ZMod (tableModulus D)) :
      (if octaveHit D n.val then (1 : ℝ) else 0) ≤
        Real.exp (-K * Real.log (3 / 2)) * (3 / 2 : ℝ) ^ tableMultiplicity D n.val +
        Real.exp (-K * Real.log (3 / 4)) *
          ∑ d ∈ Ioc (D / 2) D,
            if d ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0 := by
    have hsum0 : 0 ≤ ∑ d ∈ Ioc (D / 2) D,
        if d ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0 := by
      apply sum_nonneg
      intro d hd
      split_ifs <;> positivity
    by_cases hhit : octaveHit D n.val
    · rw [if_pos hhit]
      by_cases hlarge : K ≤ tableMultiplicity D n.val
      · exact (upper_rankin_one_le hlarge).trans (le_add_of_nonneg_right (by positivity))
      · obtain ⟨d, hlo, hhi, hdiv⟩ := hhit
        have hsingle : (3 / 4 : ℝ) ^ tableMultiplicity D n.val ≤
            ∑ e ∈ Ioc (D / 2) D,
              if e ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0 := by
          have h := single_le_sum (f := fun e : ℕ =>
              if e ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0)
            (fun e _ => by split_ifs <;> positivity) (mem_Ioc.mpr ⟨hlo, hhi⟩)
          simpa only [if_pos hdiv] using h
        calc
          1 ≤ Real.exp (-K * Real.log (3 / 4)) *
              (3 / 4 : ℝ) ^ tableMultiplicity D n.val :=
            lower_rankin_one_le (le_of_not_ge hlarge)
          _ ≤ Real.exp (-K * Real.log (3 / 4)) *
              ∑ e ∈ Ioc (D / 2) D,
                if e ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0 :=
            mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [if_neg hhit]
      positivity
  have h := uniformMean_mono hpoint
  rw [uniformMean_octaveHit, uniformMean_add, uniformMean_const_mul,
    uniformMean_const_mul, uniformMean_sum] at h
  have hsum :
      (∑ d ∈ Ioc (D / 2) D, uniformMean (fun n : ZMod (tableModulus D) =>
        if d ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0)) ≤
        (∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) *
          (∏ p ∈ D.primesLE, (1 - 1 / (4 * (p : ℝ)))) := by
    rw [sum_mul]
    apply sum_le_sum
    intro d hd
    exact uniformMean_lower_rankin
      (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1)) (mem_Ioc.mp hd).2
  calc
    octaveDensity D ≤
        Real.exp (-K * Real.log (3 / 2)) *
          uniformMean (fun n : ZMod (tableModulus D) =>
            (3 / 2 : ℝ) ^ tableMultiplicity D n.val) +
        Real.exp (-K * Real.log (3 / 4)) *
          ∑ d ∈ Ioc (D / 2) D, uniformMean (fun n : ZMod (tableModulus D) =>
            if d ∣ n.val then (3 / 4 : ℝ) ^ tableMultiplicity D n.val else 0) := h
    _ ≤ Real.exp (-K * Real.log (3 / 2)) *
          (∏ p ∈ D.primesLE, (1 + 1 / (2 * (p : ℝ) - 3))) +
        Real.exp (-K * Real.log (3 / 4)) *
          ((∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) *
            (∏ p ∈ D.primesLE, (1 - 1 / (4 * (p : ℝ))))) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (uniformMean_upper_rankin D) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
    _ = _ := by ring

/-- The octave reciprocal weight is controlled by the weighted mean estimate. -/
theorem sum_octave_omegaWeight_div_le_exp {D : ℕ} (hD : 2 ≤ D) :
    (∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) ≤
      2 * omegaMeanConstant * Real.exp ((3 / 4 : ℝ) * mertensPrimeReciprocalSum D) /
        Real.log D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlocal : ∀ d ∈ Ioc (D / 2) D,
      omegaWeight d / d ≤ (2 / (D : ℝ)) * omegaWeight d := by
    intro d hd
    have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
    have hdouble : D ≤ 2 * d := by have := (mem_Ioc.mp hd).1; omega
    have hdiv : (1 : ℝ) / d ≤ 2 / (D : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd0) hD0]
      norm_num only [one_mul]
      exact_mod_cast hdouble
    have hmul := mul_le_mul_of_nonneg_left hdiv (omegaWeight_nonneg d)
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hmul
  have hsub : Ioc (D / 2) D ⊆ Icc 1 D := fun d hd =>
    mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => omegaWeight_nonneg d)
  calc
    (∑ d ∈ Ioc (D / 2) D, omegaWeight d / d) ≤
        (2 / (D : ℝ)) * ∑ d ∈ Ioc (D / 2) D, omegaWeight d := by
      simpa only [mul_sum] using sum_le_sum hlocal
    _ ≤ (2 / (D : ℝ)) * ∑ d ∈ Icc 1 D, omegaWeight d :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 / (D : ℝ)) *
        (omegaMeanConstant * D * Real.exp ((3 / 4 : ℝ) * mertensPrimeReciprocalSum D) /
          Real.log D) := mul_le_mul_of_nonneg_left (sum_omegaWeight_le_exp hD) (by positivity)
    _ = _ := by field_simp

end

end LambertDigits.Averages.Ordinary
