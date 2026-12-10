import LambertDigits.Binary.TypeMoment
import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic

/-! # Arithmetic exceptional types in Section

The set below is the literal union of large prime-square divisors and high
powers of the retained primes.  Exact divisibility counts give a bound valid
for every positive prefix, with no additive error for each prime.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

/-- The actual exceptional integers for the cutoff `(P,k)`. -/
def badType (P k n : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n) ∨
    (∃ p ∈ P.primesLE, p ^ (k + 1) ∣ n)

/-- The large-prime part of the paper's error constant. -/
def badTypePrimeTail (P : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ P < p then (1 : ℝ) / (p : ℝ) ^ 2 else 0

/-- The error constant `c_{P,k}` of the arithmetic truncation. -/
def badTypeError (P k : ℕ) : ℝ :=
  badTypePrimeTail P + ∑ p ∈ P.primesLE, (1 : ℝ) / (p : ℝ) ^ (k + 1)

theorem badTypePrimeTail_summable (P : ℕ) :
    Summable (fun p : ℕ =>
      if p.Prime ∧ P < p then (1 : ℝ) / (p : ℝ) ^ 2 else 0) := by
  apply Summable.of_nonneg_of_le
    (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)
  · intro p
    split_ifs <;> positivity
  · intro p
    split_ifs
    · exact le_rfl
    · positivity
  · exact Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)

theorem badTypePrimeTail_nonneg (P : ℕ) : 0 ≤ badTypePrimeTail P := by
  apply tsum_nonneg
  intro p
  split_ifs <;> positivity

theorem badTypeError_nonneg (P k : ℕ) : 0 ≤ badTypeError P k := by
  exact add_nonneg (badTypePrimeTail_nonneg P) (sum_nonneg (fun p hp => by positivity))

theorem largeSquareMass_le_badTypePrimeTail (P N : ℕ) :
    (∑ p ∈ N.primesLE.filter (fun p => P < p), (1 : ℝ) / (p : ℝ) ^ 2) ≤
      badTypePrimeTail P := by
  have h := (badTypePrimeTail_summable P).sum_le_tsum
    (N.primesLE.filter (fun p => P < p)) (fun p hp => by split_ifs <;> positivity)
  calc
    _ = ∑ p ∈ N.primesLE.filter (fun p => P < p),
        if p.Prime ∧ P < p then (1 : ℝ) / (p : ℝ) ^ 2 else 0 := by
      apply sum_congr rfl
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      simp only [hpp, (mem_filter.mp hp).2, and_self, ↓reduceIte]
    _ ≤ _ := h

theorem badTypePrimeTail_le_inv {P : ℕ} (hP : 0 < P) :
    badTypePrimeTail P ≤ (1 : ℝ) / P := by
  apply Real.tsum_le_of_sum_range_le
  · intro p
    split_ifs <;> positivity
  · intro N
    rw [← sum_filter]
    have hsub : (range N).filter (fun p => p.Prime ∧ P < p) ⊆
        N.primesLE.filter (fun p => P < p) := by
      intro p hp
      obtain ⟨hpN, hpp, hpP⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_range.mp hpN).le, hpp⟩, hpP⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => by positivity)).trans
      (LambertDigits.Resonance.ZeroBlocks.supportLargeSquareMass_le hP)

/-- The exceptional proportion is bounded by the paper's actual error
constant uniformly in the prefix, without a modulus-size restriction. -/
theorem badType_prefix_mean_le (P k N : ℕ) :
    (((Ioc 0 N).filter (badType P k)).card : ℝ) / N ≤ badTypeError P k := by
  by_cases hN : N = 0
  · simp [hN, badTypeError_nonneg]
  have hNp : 0 < N := Nat.pos_of_ne_zero hN
  let large : ℕ → Prop := fun n =>
    ∃ p ∈ N.primesLE.filter (fun p => P < p), p ^ 2 ∣ n
  let small : ℕ → Prop := fun n => ∃ p ∈ P.primesLE, p ^ (k + 1) ∣ n
  have hlarge : ∀ n ∈ Ioc 0 N,
      (∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n) ↔ large n := by
    intro n hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hn
    constructor
    · rintro ⟨p, hpp, hpP, hdiv⟩
      have hpdiv : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
      have hpN : p ≤ N := (Nat.le_of_dvd hn0 hpdiv).trans hnN
      exact ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hpp⟩, hpP⟩, hdiv⟩
    · rintro ⟨p, hp, hdiv⟩
      exact ⟨p, Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
        (mem_filter.mp hp).2, hdiv⟩
  have heq : (Ioc 0 N).filter (badType P k) =
      (Ioc 0 N).filter large ∪ (Ioc 0 N).filter small := by
    ext n
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hn, hl | hs⟩
      · exact Or.inl ⟨hn, (hlarge n hn).mp hl⟩
      · exact Or.inr ⟨hn, hs⟩
    · rintro (⟨hn, hl⟩ | ⟨hn, hs⟩)
      · exact ⟨hn, Or.inl ((hlarge n hn).mpr hl)⟩
      · exact ⟨hn, Or.inr hs⟩
  have hc : (((Ioc 0 N).filter (badType P k)).card : ℝ) ≤
      (((Ioc 0 N).filter large).card : ℝ) +
        (((Ioc 0 N).filter small).card : ℝ) := by
    rw [heq]
    exact_mod_cast card_union_le ((Ioc 0 N).filter large) ((Ioc 0 N).filter small)
  have hl := LambertDigits.Resonance.ZeroBlocks.positive_divisibility_union_fraction_le hNp
    (N.primesLE.filter (fun p => P < p)) (fun p => p ^ 2)
    (fun p hp => pow_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos _)
  have hs := LambertDigits.Resonance.ZeroBlocks.positive_divisibility_union_fraction_le hNp P.primesLE
    (fun p => p ^ (k + 1)) (fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _)
  change (((Ioc 0 N).filter large).card : ℝ) / N ≤ _ at hl
  change (((Ioc 0 N).filter small).card : ℝ) / N ≤ _ at hs
  simp only [Nat.cast_pow] at hl hs
  calc
    _ ≤ (((Ioc 0 N).filter large).card : ℝ) / N +
        (((Ioc 0 N).filter small).card : ℝ) / N := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)
    _ ≤ badTypePrimeTail P + ∑ p ∈ P.primesLE, (1 : ℝ) / (p : ℝ) ^ (k + 1) :=
      add_le_add (hl.trans (largeSquareMass_le_badTypePrimeTail P N)) hs
    _ = _ := rfl

theorem badType_prefix_count_le (P k N : ℕ) :
    (((Ioc 0 N).filter (badType P k)).card : ℝ) ≤
      (N : ℝ) * badTypeError P k := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have h := (div_le_iff₀ hNr).mp (badType_prefix_mean_le P k N)
    simpa only [mul_comm] using h

/-- Cauchy--Schwarz now uses the actual arithmetic second moment and the
actual divisibility exceptional set.  It is uniform even for small prefixes. -/
theorem badType_dStar_prefix_mean_le (S₀ : Finset ℕ) (P k N : ℕ) :
    (∑ n ∈ (Ioc 0 N).filter (badType P k), (dStar S₀ n : ℝ)) / N ≤
      Real.sqrt (dStarMomentConstant S₀ * badTypeError P k) := by
  by_cases hN : N = 0
  · simp only [hN, Nat.cast_zero, div_zero]
    exact Real.sqrt_nonneg _
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let A := (Ioc 0 N).filter (badType P k)
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun n => (dStar S₀ n : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hm : (∑ n ∈ A, (dStar S₀ n : ℝ) ^ 2) ≤
      dStarMomentConstant S₀ * (N : ℝ) := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n hn hnot => sq_nonneg _)).trans (dStar_sq_prefix_le S₀ N)
  have hc : (A.card : ℝ) ≤ (N : ℝ) * badTypeError P k :=
    badType_prefix_count_le P k N
  have hsq : (∑ n ∈ A, (dStar S₀ n : ℝ)) ^ 2 ≤
      (dStarMomentConstant S₀ * N) * (N * badTypeError P k) :=
    hcs.trans (mul_le_mul hm hc (Nat.cast_nonneg _)
      (mul_nonneg (dStarMomentConstant_pos S₀).le (Nat.cast_nonneg N)))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hNr)).mpr
  change (∑ n ∈ A, (dStar S₀ n : ℝ)) ^ 2 ≤ _
  nlinarith

theorem badTypePrimeTail_tendsto_zero :
    Tendsto badTypePrimeTail atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall badTypePrimeTail_nonneg) _
    tendsto_one_div_atTop_nhds_zero_nat
  exact (eventually_gt_atTop 0).mono (fun P hP => badTypePrimeTail_le_inv hP)

/-- With the retained prime set fixed, only its geometric high-power tails
remain as the exponent cutoff tends to infinity. -/
theorem badTypeError_tendsto_primeTail (P : ℕ) :
    Tendsto (badTypeError P) atTop (𝓝 (badTypePrimeTail P)) := by
  have hsum : Tendsto
      (fun k : ℕ => ∑ p ∈ P.primesLE, (1 : ℝ) / (p : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (x := atTop) P.primesLE
      (f := fun p k : ℕ => (1 : ℝ) / (p : ℝ) ^ (k + 1))
      (a := fun _ => (0 : ℝ)) (fun p hp => ?_)
    · simpa only [sum_const_zero] using h
    · have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hp0.le) ((inv_lt_one₀ hp0).mpr hp1)).mul_const (p : ℝ)⁻¹
      simpa only [zero_mul, mul_zero, pow_succ, inv_pow, one_div, mul_inv_rev, mul_comm] using hpow
  change Tendsto
    (fun k : ℕ => badTypePrimeTail P + ∑ p ∈ P.primesLE, (1 : ℝ) / (p : ℝ) ^ (k + 1))
    atTop (𝓝 (badTypePrimeTail P))
  simpa only [add_zero] using tendsto_const_nhds.add hsum

/-- The cutoffs can be chosen in the paper's order, first `P`, then `k`,
to make the literal arithmetic error arbitrarily small. -/
theorem exists_badTypeError_lt {ε : ℝ} (hε : 0 < ε) (P₀ k₀ : ℕ) :
    ∃ P ≥ P₀, ∃ k ≥ k₀, badTypeError P k < ε := by
  have htail := badTypePrimeTail_tendsto_zero.eventually_lt_const (half_pos hε)
  obtain ⟨P, hPP, hP⟩ := ((eventually_ge_atTop P₀).and htail).exists
  have hgap : badTypePrimeTail P < ε := hP.trans (half_lt_self hε)
  have herr := (badTypeError_tendsto_primeTail P).eventually_lt_const hgap
  obtain ⟨k, hkk, hk⟩ := ((eventually_ge_atTop k₀).and herr).exists
  exact ⟨P, hPP, k, hkk, hk⟩

/-- One explicit cofinal choice of cutoffs.  The argument only uses
`P ≤ 2^P` and the exact prime-square tail estimate. -/
theorem badTypeError_diagonal_le {P : ℕ} (hP : 0 < P) :
    badTypeError P (2 * P) ≤ 2 / (P : ℝ) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hsmall : (∑ p ∈ P.primesLE, (1 : ℝ) / (p : ℝ) ^ (2 * P + 1)) ≤
      (1 : ℝ) / P := by
    calc
      _ ≤ ∑ _p ∈ P.primesLE, (1 : ℝ) / (P : ℝ) ^ 2 := by
        apply sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (sq_pos_of_pos hPr)
        have hpow : P ^ 2 ≤ p ^ (2 * P + 1) := by
          calc
            _ ≤ (2 ^ P) ^ 2 :=
              Nat.pow_le_pow_left (show P < 2 ^ P from Nat.lt_two_pow_self).le 2
            _ = 2 ^ (2 * P) := by rw [← pow_mul, Nat.mul_comm P 2]
            _ ≤ 2 ^ (2 * P + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ p ^ (2 * P + 1) :=
              Nat.pow_le_pow_left (Nat.prime_of_mem_primesLE hp).two_le _
        exact_mod_cast hpow
      _ = (P.primesLE.card : ℝ) / (P : ℝ) ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ (P : ℝ) / (P : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (by exact_mod_cast LambertDigits.Resonance.ZeroBlocks.primesLE_card_le P) (sq_nonneg _)
      _ = _ := by field_simp
  have htail := badTypePrimeTail_le_inv hP
  unfold badTypeError
  calc
    _ ≤ (1 : ℝ) / P + 1 / P := add_le_add htail hsmall
    _ = _ := by ring

theorem badTypeError_diagonal_tendsto_zero :
    Tendsto (fun P : ℕ => badTypeError P (2 * P)) atTop (𝓝 0) := by
  have hu : Tendsto (fun P : ℕ => (2 : ℝ) / P) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun P => badTypeError_nonneg P (2 * P))) _ hu
  exact (eventually_gt_atTop 0).mono (fun P hP => badTypeError_diagonal_le hP)

#print axioms badType_prefix_mean_le
#print axioms badType_prefix_count_le
#print axioms badType_dStar_prefix_mean_le
#print axioms exists_badTypeError_lt

end LambertDigits.Binary
