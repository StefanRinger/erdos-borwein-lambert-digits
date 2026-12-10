import LambertDigits.Digits.Laws.Assumptions
import LambertDigits.Digits.Laws.MarksMoment
import Mathlib.Data.Nat.Periodic

/-! # Elementary existence of the natural mark densities

The periodic approximant is the odd divisor mark of `gcd n ((K!)^(2*K+2))`.
It differs from the original mark only when a square `d^2`, with `d > K`,
divides `n`.  For `K ≥ 1`, the exceptional prefix proportion is at most `1/K`.
This is the binary specialization of the periodic-cutoff argument in Lemma.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws
noncomputable section

/-- One cutoff controls both large squared primes and large small-prime valuations. -/
def HasLargeSquare (K n : ℕ) : Prop := ∃ d : ℕ, K < d ∧ d ^ 2 ∣ n

attribute [local instance] Classical.propDecidable

def markPeriod (K : ℕ) : ℕ := K.factorial ^ (2 * K + 2)

theorem markPeriod_pos (K : ℕ) : 0 < markPeriod K := by
  unfold markPeriod
  exact pow_pos (Nat.factorial_pos K) _

/-- A genuinely periodic approximation to the full integer mark. -/
def periodicMark (K n : ℕ) : ℕ := markU (n.gcd (markPeriod K))

theorem periodicMark_periodic (K : ℕ) : Function.Periodic (periodicMark K) (markPeriod K) := by
  intro n
  simp only [periodicMark, Nat.gcd_add_self_left]

theorem prime_le_cutoff_of_no_large_square {K n p : ℕ} (hn : n ≠ 0)
    (hgood : ¬ HasLargeSquare K n) (hp : p.Prime) (ha : 2 ≤ n.factorization p) :
    p ≤ K := by
  by_contra h
  exact hgood ⟨p, by omega, (hp.pow_dvd_iff_le_factorization hn).mpr ha⟩

theorem valuation_le_of_no_large_square {K n p : ℕ} (hn : n ≠ 0)
    (hgood : ¬ HasLargeSquare K n) (hp : p.Prime) :
    n.factorization p ≤ 2 * K + 1 := by
  by_contra h
  have hpow : K < p ^ (K + 1) := lt_trans (Nat.lt_succ_self K) (Nat.lt_pow_self hp.one_lt)
  apply hgood
  refine ⟨p ^ (K + 1), hpow, ?_⟩
  rw [← pow_mul]
  exact (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)

theorem factorization_markPeriod_ge {K p : ℕ} (hp : p.Prime) (hpK : p ≤ K) :
    2 * K + 2 ≤ (markPeriod K).factorization p := by
  have hfac : 1 ≤ K.factorial.factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero K) (Nat.dvd_factorial hp.pos hpK)
  rw [markPeriod, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  nlinarith

private theorem ordCompl_succ_eq_one_of_le_one {a : ℕ} (ha : a ≤ 1) :
    ordCompl[2] (a + 1) = 1 := by
  have hcases : a = 0 ∨ a = 1 := by omega
  rcases hcases with rfl | rfl
  · simpa using (Nat.ordCompl_self_pow (k := 0) Nat.prime_two)
  · simpa using (Nat.ordCompl_self_pow (k := 1) Nat.prime_two)

private theorem ordCompl_prod_local {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ordCompl[2] (∏ i ∈ s, f i) = ∏ i ∈ s, ordCompl[2] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, Nat.ordCompl_mul, ih]

theorem markU_eq_primeFactors_prod {n : ℕ} (hn : n ≠ 0) :
    markU n = ∏ p ∈ n.primeFactors, ordCompl[2] (n.factorization p + 1) := by
  rw [markU_eq_ordCompl, LambertDigits.Digits.Foundation.BinaryObstruction.tau, Nat.card_divisors hn, ordCompl_prod_local]

theorem markU_eq_periodicMark_of_no_large_square {K n : ℕ} (hn : n ≠ 0)
    (hgood : ¬ HasLargeSquare K n) :
    markU n = periodicMark K n := by
  let g := n.gcd (markPeriod K)
  have hg : g ≠ 0 := Nat.gcd_ne_zero_right (markPeriod_pos K).ne'
  have hgdvd : g ∣ n := Nat.gcd_dvd_left _ _
  have hlocal : ∀ p ∈ n.primeFactors,
      ordCompl[2] (n.factorization p + 1) = ordCompl[2] (g.factorization p + 1) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hgf : g.factorization p = min (n.factorization p) ((markPeriod K).factorization p) := by
      simp only [g, Nat.factorization_gcd hn (markPeriod_pos K).ne', Finsupp.inf_apply]
    by_cases hsmall : n.factorization p ≤ 1
    · rw [ordCompl_succ_eq_one_of_le_one hsmall,
        ordCompl_succ_eq_one_of_le_one ((hgf ▸ min_le_left _ _).trans hsmall)]
    · have hpK := prime_le_cutoff_of_no_large_square hn hgood hprime (by omega)
      have hv := valuation_le_of_no_large_square hn hgood hprime
      have hM := factorization_markPeriod_ge hprime hpK
      rw [hgf, min_eq_left (by omega)]
  change markU n = markU g
  rw [markU_eq_primeFactors_prod hn, markU_eq_primeFactors_prod hg]
  rw [prod_congr rfl hlocal]
  symm
  apply prod_subset (Nat.primeFactors_mono hgdvd hn)
  intro p hp hpg
  have hz : g.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hpg
  simp [hz]

/-- Exact positive-prefix count of multiples, including the endpoint convention of the interface. -/
theorem card_positive_multiples (N d : ℕ) :
    ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have heq : (Icc 1 N).filter (fun n => d ∣ n) =
      (range (N + 1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [heq]
  exact Nat.card_multiples' N d

theorem largeSquare_count_le_sum_multiples (K N : ℕ) :
    ((Icc 1 N).filter (HasLargeSquare K)).card ≤ ∑ d ∈ Ioc K N, N / d ^ 2 := by
  classical
  have hsub : (Icc 1 N).filter (HasLargeSquare K) ⊆
      (Ioc K N).biUnion (fun d => (Icc 1 N).filter (fun n => d ^ 2 ∣ n)) := by
    intro n hn
    obtain ⟨hnI, d, hdK, hd⟩ := mem_filter.mp hn
    have hnpos : 0 < n := by have := (mem_Icc.mp hnI).1; omega
    have hdsq : d ^ 2 ≤ n := Nat.le_of_dvd hnpos hd
    have hdle : d ≤ n := by nlinarith
    exact mem_biUnion.mpr ⟨d, mem_Ioc.mpr ⟨hdK, hdle.trans (mem_Icc.mp hnI).2⟩,
      mem_filter.mpr ⟨hnI, hd⟩⟩
  calc
    _ ≤ ((Ioc K N).biUnion (fun d => (Icc 1 N).filter (fun n => d ^ 2 ∣ n))).card :=
      card_le_card hsub
    _ ≤ ∑ d ∈ Ioc K N, ((Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card := card_biUnion_le
    _ = _ := by simp only [card_positive_multiples]

theorem sum_inv_sq_Ioc_le_sub_inv {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    (∑ d ∈ Ioc K N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (N : ℝ) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ioc_succ_top hN]
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hstep : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤
        1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
      calc
        _ ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = _ := by field_simp; ring
    simp only [Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

theorem sum_inv_sq_Ioc_le_inv {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (∑ d ∈ Ioc K N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  by_cases hKN : K ≤ N
  · exact (sum_inv_sq_Ioc_le_sub_inv hK hKN).trans (sub_le_self _ (by positivity))
  · have hempty : Ioc K N = ∅ := by ext d; simp; omega
    simp only [hempty, sum_empty]
    positivity

/-- The explicit prefix estimate for the entire exceptional set, without a prime sum. -/
theorem largeSquare_count_le_div {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (((Icc 1 N).filter (HasLargeSquare K)).card : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
  classical
  calc
    _ ≤ ∑ d ∈ Ioc K N, ((N / d ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast largeSquare_count_le_sum_multiples K N
    _ ≤ ∑ d ∈ Ioc K N, (N : ℝ) / (d : ℝ) ^ 2 := by
      apply sum_le_sum
      intro d hd
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by have := (mem_Ioc.mp hd).1; omega)
      apply (le_div_iff₀ (pow_pos hdpos 2)).mpr
      exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
    _ = (N : ℝ) * ∑ d ∈ Ioc K N, (1 : ℝ) / (d : ℝ) ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ (N : ℝ) * (1 / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le_inv hK N) (Nat.cast_nonneg N)
    _ = _ := by ring

theorem largeSquare_frequency_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (((Icc 1 N).filter (HasLargeSquare K)).card : ℝ) / N ≤ 1 / (K : ℝ) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_iff₀ hNp).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using largeSquare_count_le_div hK N

def prefixPredicateFrequency (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Icc 1 N).filter P).card : ℝ) / N

theorem card_positive_filter_eq_count_shift (P : ℕ → Prop) (N : ℕ) :
    ((Icc 1 N).filter P).card = Nat.count (fun n => P (n + 1)) N := by
  rw [Nat.count_eq_card_filter_range]
  symm
  refine card_bij (fun n _ => n + 1) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hn.2⟩
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    refine ⟨n - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    simpa only [Nat.sub_add_cancel hn.1.1] using hn.2

theorem periodic_count_mul (P : ℕ → Prop) {q : ℕ} (hp : Function.Periodic P q) (k : ℕ) :
    Nat.count P (q * k) = k * Nat.count P q := by
  have hshift (j : ℕ) : (fun i => P (q * j + i)) = P := by
    funext i
    simpa only [Nat.cast_id, mul_comm, add_comm] using (hp.nat_mul j) i
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.mul_succ, Nat.count_add, hshift, ih]
    ring

theorem periodic_count_decomp (P : ℕ → Prop) {q : ℕ} (hp : Function.Periodic P q) (N : ℕ) :
    Nat.count P N = (N / q) * Nat.count P q + Nat.count P (N % q) := by
  have hshift : (fun i => P (q * (N / q) + i)) = P := by
    funext i
    simpa only [Nat.cast_id, mul_comm, add_comm] using (hp.nat_mul (N / q)) i
  calc
    _ = Nat.count P (q * (N / q) + N % q) := congrArg (Nat.count P) (Nat.div_add_mod N q).symm
    _ = _ := by simp only [Nat.count_add, periodic_count_mul P hp, hshift]

theorem periodic_count_error (P : ℕ → Prop) {q : ℕ} (hq : 0 < q)
    (hp : Function.Periodic P q) (N : ℕ) :
    |(Nat.count P N : ℝ) - (N : ℝ) * ((Nat.count P q : ℝ) / q)| ≤ q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmod : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N hq
  have hr0 : (0 : ℝ) ≤ (N % q : ℕ) := Nat.cast_nonneg _
  have hcount : (Nat.count P (N % q) : ℝ) ≤ (N % q : ℕ) := by exact_mod_cast Nat.count_le P
  have hcount0 : (0 : ℝ) ≤ Nat.count P (N % q) := Nat.cast_nonneg _
  have htotal : (Nat.count P q : ℝ) ≤ q := by exact_mod_cast Nat.count_le P
  have hfrac0 : 0 ≤ (Nat.count P q : ℝ) / q := by positivity
  have hfrac1 : (Nat.count P q : ℝ) / q ≤ 1 := (div_le_one hqR).mpr htotal
  have heqN : (N : ℝ) = q * (N / q : ℕ) + (N % q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod N q).symm
  rw [periodic_count_decomp P hp N, Nat.cast_add, Nat.cast_mul, heqN]
  have heq : ((N / q : ℕ) : ℝ) * Nat.count P q + Nat.count P (N % q) -
      ((q : ℝ) * (N / q : ℕ) + (N % q : ℕ)) * ((Nat.count P q : ℝ) / q) =
        Nat.count P (N % q) - (N % q : ℕ) * ((Nat.count P q : ℝ) / q) := by
    field_simp
    ring
  rw [heq]
  apply abs_le.mpr
  have hprod0 := mul_nonneg hr0 hfrac0
  have hprod1 := mul_le_mul_of_nonneg_left hfrac1 hr0
  constructor <;> nlinarith

theorem tendsto_periodic_count_frequency (P : ℕ → Prop) {q : ℕ} (hq : 0 < q)
    (hp : Function.Periodic P q) :
    Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / N) atTop
      (𝓝 ((Nat.count P q : ℝ) / q)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hzero : Tendsto (fun N : ℕ => (q : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero.eventually_lt_const hε)
  refine ⟨max 1 N, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb := periodic_count_error P hq hp n
  have he : dist ((Nat.count P n : ℝ) / n) ((Nat.count P q : ℝ) / q) ≤ (q : ℝ) / n := by
    rw [Real.dist_eq]
    have heq : (Nat.count P n : ℝ) / n - (Nat.count P q : ℝ) / q =
        ((Nat.count P n : ℝ) - n * ((Nat.count P q : ℝ) / q)) / n := by field_simp
    rw [heq, abs_div, abs_of_pos hn0]
    exact div_le_div_of_nonneg_right hb hn0.le
  exact he.trans_lt (hN n (by omega))

theorem exists_prefixPredicateFrequency_of_periodic (P : ℕ → Prop) {q : ℕ}
    (hq : 0 < q) (hp : Function.Periodic P q) :
    ∃ d : ℝ, Tendsto (prefixPredicateFrequency P) atTop (𝓝 d) := by
  have hshift : Function.Periodic (fun n => P (n + 1)) q := by
    intro n
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp (n + 1)
  refine ⟨(Nat.count (fun n => P (n + 1)) q : ℝ) / q, ?_⟩
  unfold prefixPredicateFrequency
  simpa only [card_positive_filter_eq_count_shift] using
    tendsto_periodic_count_frequency (fun n => P (n + 1)) hq hshift
/-- Two predicate frequencies differ by at most the frequency of a set containing
all their disagreements; the bound is valid even at the junk prefix N = 0. -/
theorem prefixPredicateFrequency_dist_le_exception (P Q B : ℕ → Prop) (N : ℕ)
    (hagree : ∀ n ∈ Icc 1 N, ¬ B n → (P n ↔ Q n)) :
    dist (prefixPredicateFrequency P N) (prefixPredicateFrequency Q N) ≤
      prefixPredicateFrequency B N := by
  have hcount (A : ℕ → Prop) : (((Icc 1 N).filter A).card : ℝ) =
      ∑ n ∈ Icc 1 N, (if A n then 1 else 0 : ℝ) := by
    rw [← sum_filter]
    simp
  unfold prefixPredicateFrequency
  have habsN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [Real.dist_eq, ← sub_div, abs_div, habsN]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [hcount P, hcount Q, hcount B, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, |(if P n then 1 else 0 : ℝ) - (if Q n then 1 else 0 : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      by_cases hB : B n
      · by_cases hP : P n <;> by_cases hQ : Q n <;> simp [hB, hP, hQ]
      · have hPQ := hagree n hn hB
        simp [hPQ, hB]

theorem markEvent_periodic_error (P : ℕ → Prop) {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    dist (prefixPredicateFrequency (fun n => P (markU n)) N)
      (prefixPredicateFrequency (fun n => P (periodicMark K n)) N) ≤ 1 / (K : ℝ) := by
  apply le_trans (prefixPredicateFrequency_dist_le_exception
    (fun n => P (markU n)) (fun n => P (periodicMark K n)) (HasLargeSquare K) N ?_)
  · exact largeSquare_frequency_le hK N
  · intro n hn hgood
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [markU_eq_periodicMark_of_no_large_square hn0 hgood]

theorem markEventFrequency_cauchy (P : ℕ → Prop) :
    CauchySeq (prefixPredicateFrequency (fun n => P (markU n))) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hinv : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall := hinv.eventually_lt_const (by positivity : 0 < ε / 8)
  obtain ⟨K, hK, hsmallK⟩ := ((eventually_ge_atTop 1).and hsmall).exists
  have hperiod : Function.Periodic (fun n => P (periodicMark K n)) (markPeriod K) :=
    (periodicMark_periodic K).comp P
  obtain ⟨d, hd⟩ := exists_prefixPredicateFrequency_of_periodic
    (fun n => P (periodicMark K n)) (markPeriod_pos K) hperiod
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd (ε / 4) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hem := markEvent_periodic_error P hK m
  have hen := markEvent_periodic_error P hK n
  have hrm := hN m hm
  have hrn := hN n hn
  have ht₁ := dist_triangle
    (prefixPredicateFrequency (fun n => P (markU n)) m)
    (prefixPredicateFrequency (fun n => P (periodicMark K n)) m)
    (prefixPredicateFrequency (fun n => P (markU n)) n)
  have ht₂ := dist_triangle
    (prefixPredicateFrequency (fun n => P (periodicMark K n)) m) d
    (prefixPredicateFrequency (fun n => P (markU n)) n)
  have ht₃ := dist_triangle d
    (prefixPredicateFrequency (fun n => P (periodicMark K n)) n)
    (prefixPredicateFrequency (fun n => P (markU n)) n)
  have hrn' : dist d (prefixPredicateFrequency (fun n => P (periodicMark K n)) n) < ε / 4 := by
    simpa only [dist_comm] using hrn
  have hen' : dist (prefixPredicateFrequency (fun n => P (periodicMark K n)) n)
      (prefixPredicateFrequency (fun n => P (markU n)) n) ≤ 1 / (K : ℝ) := by
    simpa only [dist_comm] using hen
  linarith

/-- Every fixed set of integer marks has a natural source density. -/
theorem exists_markEvent_density (P : ℕ → Prop) :
    ∃ d : ℝ, Tendsto (prefixPredicateFrequency (fun n => P (markU n))) atTop (𝓝 d) :=
  cauchySeq_tendsto_of_complete (markEventFrequency_cauchy P)

/-- The canonical residue densities, now constructed elementarily rather than assumed. -/
def elementaryMarkDensity : MarkDensity := fun R γ =>
  Classical.choose (exists_markEvent_density (fun u => u % 2 ^ R = γ.val.val))

theorem elementaryMarkDensity_spec : marksDensities elementaryMarkDensity := by
  intro R hR γ
  have h := Classical.choose_spec (exists_markEvent_density (fun u => u % 2 ^ R = γ.val.val))
  unfold prefixPredicateFrequency at h
  unfold elementaryMarkDensity
  exact h.congr (fun N => by congr)

theorem exists_marks_densities : ∃ π : MarkDensity, marksDensities π :=
  ⟨elementaryMarkDensity, elementaryMarkDensity_spec⟩

theorem oddResidue_zero_false (γ : OddResidue 0) : False := by
  have hlt : γ.val.val < 1 := by simpa using γ.val.isLt
  have hz : γ.val.val = 0 := by omega
  have hodd := γ.property
  simpa [hz] using hodd

/-- Actual natural source densities determine the entire residue family uniquely. -/
theorem marksDensities.unique {π ρ : MarkDensity} (hπ : marksDensities π) (hρ : marksDensities ρ) :
    π = ρ := by
  funext R γ
  by_cases hR : R = 0
  · subst R
    exact False.elim (oddResidue_zero_false γ)
  · exact tendsto_nhds_unique (hπ R (by omega) γ) (hρ R (by omega) γ)

theorem marksDensities.eq_elementary {π : MarkDensity} (hπ : marksDensities π) :
    π = elementaryMarkDensity :=
  hπ.unique elementaryMarkDensity_spec

end
end LambertDigits.Digits.Laws
