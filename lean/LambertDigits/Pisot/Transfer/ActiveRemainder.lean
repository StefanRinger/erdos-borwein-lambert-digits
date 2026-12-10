import LambertDigits.Pisot.Transfer.ActiveModel

/-! # Signed remainder coordinates on the actual real AP sample

The argument uses CRT counting, root separation and the Mertens estimate.
The interface accommodates integer offsets and prime weights.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Pisot.Transfer
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

def integerDivisorCount (P : Finset ℕ) (n : ℕ) (t : ℤ) : ℕ :=
  (P.filter fun p : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card

theorem integer_divisor_count_eq_nat_shift (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (t : ℤ) :
    integerDivisorCount P n t =
      LambertDigits.Foundations.Entropy.Remainder.divisorCount P (n + LambertDigits.Sieve.natShift {t} P t) := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  exact (LambertDigits.Sieve.nat_shift_divisible_iff {t} P hP n (mem_singleton_self t) hp).symm

theorem integer_divisor_count_eq_to_nat (P : Finset ℕ) (n : ℕ) (t : ℤ)
    (hpos : 0 ≤ (n : ℤ) + t) :
    integerDivisorCount P n t =
      LambertDigits.Foundations.Entropy.Remainder.divisorCount P (Int.toNat ((n : ℤ) + t)) := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  exact LambertDigits.Sieve.int_divisible_iff_to_nat_divisible p n t hpos

/-- The existing exact finite interchange, transported by the common shift.
-/
theorem sum_integer_divisor_count (S P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℤ) :
    (∑ n ∈ S, (integerDivisorCount P n t : ℝ)) =
      ∑ p ∈ P, (((S.filter fun n : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card : ℕ) : ℝ) := by
  simp_rw [integer_divisor_count_eq_nat_shift P hP]
  rw [LambertDigits.Foundations.Entropy.Remainder.sum_divisor_count]
  apply sum_congr rfl
  intro p hp
  apply congrArg (fun k : ℕ => (k : ℝ))
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n _
  exact LambertDigits.Sieve.nat_shift_divisible_iff {t} P hP n (mem_singleton_self t) hp

/-- A one-prime CRT count on the real source, with the exact signed offset. -/
theorem real_signed_prime_count_error {N : ℝ} (hN : 0 ≤ N)
    {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hcop : p.Coprime Q)
    (s : Fin Q) (t : ℤ) :
    |(((probe N Q s).filter fun n : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card : ℝ) -
      (N / Q) / p| ≤ 1 := by
  let u := LambertDigits.Sieve.natShift {t} {p} t
  have hP : ∀ q ∈ ({p} : Finset ℕ), q.Prime := by
    intro q hq
    simpa only [mem_singleton.mp hq] using hp
  have hPQ : ∀ q ∈ ({p} : Finset ℕ), q.Coprime Q := by
    intro q hq
    simpa only [mem_singleton.mp hq] using hcop
  have hdiam : ∀ q ∈ ({p} : Finset ℕ), ∀ v ∈ ({u} : Finset ℕ),
      ∀ w ∈ ({u} : Finset ℕ), |(v : ℝ) - w| < (q : ℝ) := by
    intro q hq v hv w hw
    rw [mem_singleton.mp hq, mem_singleton.mp hv, mem_singleton.mp hw, sub_self, abs_zero]
    exact_mod_cast hp.pos
  have h := LambertDigits.Sieve.hits_sample_card_error N hN Q hQ {u} {p} hP hPQ hdiam s
  simp only [LambertDigits.Sieve.hitsSample, LambertDigits.Sieve.primeHits, mem_singleton,
    forall_eq, exists_eq_left, card_singleton, Nat.cast_one, prod_singleton, one_pow,
    mul_one_div] at h
  have he (n : ℕ) : p ∣ n + u ↔ (p : ℤ) ∣ (n : ℤ) + t :=
    LambertDigits.Sieve.nat_shift_divisible_iff {t} {p} hP n (mem_singleton_self t) (mem_singleton_self p)
  simpa only [he] using h

/-- Normalization retains both interval boundary errors, as in the entropy estimate. -/
theorem real_signed_prime_count_le {N : ℝ} (hN : 0 ≤ N)
    {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hcop : p.Coprime Q)
    (s : Fin Q) (t : ℤ) :
    (((probe N Q s).filter fun n : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card : ℝ) ≤
      ((probe N Q s).card : ℝ) / p + 2 := by
  have hcount := (abs_le.mp (real_signed_prime_count_error hN hQ hp hcop s t)).2
  have hbase := (abs_lt.mp (sample_card_error_sharp N Q s hN hQ)).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdivide : (N / Q) / p ≤ ((probe N Q s).card : ℝ) / p + 1 := by
    apply (div_le_iff₀ hp0).mpr
    have hcancel : (((probe N Q s).card : ℝ) / p + 1) * p =
        ((probe N Q s).card : ℝ) + p := by field_simp
    rw [hcancel]
    linarith
  linarith

def activeRemainderSum (f : ℕ → ℤ) (D : ℕ) (inside : Finset ℕ) (z : ℤ) : ℤ :=
  ∑ p ∈ z.toNat.primeFactors.filter (fun p => D < p ∧ p ∉ inside), f p

/-- Weighted integer remainders are bounded by C times the corresponding unweighted count. -/
theorem abs_active_remainder_sum_le {f : ℕ → ℤ} {C : ℝ}
    (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (D : ℕ) (inside : Finset ℕ) (z : ℤ) :
    |(activeRemainderSum f D inside z : ℝ)| ≤
      C * (LambertDigits.Foundations.Entropy.remainderCount D inside z.toNat : ℝ) := by
  unfold activeRemainderSum
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ p ∈ z.toNat.primeFactors.filter (fun p => D < p ∧ p ∉ inside), |(f p : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ z.toNat.primeFactors.filter (fun p => D < p ∧ p ∉ inside), C := by
      apply sum_le_sum
      intro p hp
      exact hbound p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    _ = _ := by simp [LambertDigits.Foundations.Entropy.remainderCount, mul_comm]

theorem real_signed_reciprocal_mean_le {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime Q) :
    classesMean N Q s.val (fun n => (integerDivisorCount P n t : ℝ)) ≤
      (∑ p ∈ P, 1 / (p : ℝ)) + 2 * (P.card : ℝ) / (probe N Q s).card := by
  have hN0 : 0 ≤ N := (by exact_mod_cast hQ.le : (0 : ℝ) ≤ Q).trans hN
  have hc : (0 : ℝ) < (probe N Q s).card := by
    exact_mod_cast card_pos.mpr (initial_class_nonempty_sharp N Q s.val hQ hN)
  unfold classesMean
  change (∑ n ∈ probe N Q s, (integerDivisorCount P n t : ℝ)) /
    (probe N Q s).card ≤ _
  rw [sum_integer_divisor_count _ _ hP]
  calc
    _ ≤ (∑ p ∈ P, (((probe N Q s).card : ℝ) / p + 2)) / (probe N Q s).card := by
      apply div_le_div_of_nonneg_right _ hc.le
      exact sum_le_sum (fun p hp => real_signed_prime_count_le hN0 hQ (hP p hp) (hcop p hp) s t)
    _ = _ := by
      simp_rw [div_eq_mul_inv]
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_const, nsmul_eq_mul, one_mul]
      field_simp [hc.ne']

theorem real_signed_large_mean_le {N : ℝ} {Q X : ℕ}
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, Int.toNat ((n : ℤ) + t) ≤ X)
    (hlarge : ∀ p ∈ P, Nat.sqrt X < p) :
    classesMean N Q s.val (fun n => (integerDivisorCount P n t : ℝ)) ≤ 1 := by
  have hc : (0 : ℝ) < (probe N Q s).card := by
    exact_mod_cast card_pos.mpr (initial_class_nonempty_sharp N Q s.val hQ hN)
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _n ∈ probe N Q s, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [integer_divisor_count_eq_to_nat _ _ _ (hpos n hn).le]
      have hn0 : Int.toNat ((n : ℤ) + t) ≠ 0 := by
        have hz := hpos n hn
        omega
      exact_mod_cast LambertDigits.Foundations.Entropy.Remainder.large_prime_divisors_card_le_one P hP hn0 (hX n hn) hlarge
    _ = _ := by simp

theorem real_signed_mean_split (N : ℝ) (Q : ℕ) (s : Fin Q) (t : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (cut : ℕ) :
    classesMean N Q s.val (fun n => (integerDivisorCount P n t : ℝ)) =
      classesMean N Q s.val
        (fun n => (integerDivisorCount (P.filter fun p => p ≤ cut) n t : ℝ)) +
      classesMean N Q s.val
        (fun n => (integerDivisorCount (P.filter fun p => ¬ p ≤ cut) n t : ℝ)) := by
  unfold classesMean
  rw [sum_integer_divisor_count _ P hP,
    sum_integer_divisor_count _ _ (fun p hp => hP p (mem_filter.mp hp).1),
    sum_integer_divisor_count _ _ (fun p hp => hP p (mem_filter.mp hp).1)]
  rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ cut)
    (fun p => (((initialClass N Q s.val).filter
      fun n : ℕ => (p : ℤ) ∣ (n : ℤ) + t).card : ℝ)), add_div]

/-- The existing square-root split, with signed offsets and the exact real source. -/
theorem real_signed_mean_sharp {N : ℝ} {Q X : ℕ}
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime Q)
    (hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, Int.toNat ((n : ℤ) + t) ≤ X) :
    classesMean N Q s.val (fun n => (integerDivisorCount P n t : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt X), 1 / (p : ℝ)) +
        2 * (Nat.sqrt X : ℝ) / (probe N Q s).card + 1 := by
  let V := P.filter (fun p => p ≤ Nat.sqrt X)
  let W := P.filter (fun p => ¬ p ≤ Nat.sqrt X)
  have hcard : (V.card : ℝ) ≤ Nat.sqrt X := by
    have hsub : V ⊆ Ioc 0 (Nat.sqrt X) := by
      intro p hp
      exact mem_Ioc.mpr ⟨(hP p (mem_filter.mp hp).1).pos, (mem_filter.mp hp).2⟩
    have hcardNat : V.card ≤ Nat.sqrt X := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
    exact_mod_cast hcardNat
  have hs := real_signed_reciprocal_mean_le hQ hN s t V
    (fun p hp => hP p (mem_filter.mp hp).1)
    (fun p hp => hcop p (mem_filter.mp hp).1)
  have hl := real_signed_large_mean_le hQ hN s t W
    (fun p hp => hP p (mem_filter.mp hp).1) hpos hX
    (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have he : 2 * (V.card : ℝ) / (probe N Q s).card ≤
      2 * (Nat.sqrt X : ℝ) / (probe N Q s).card :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)
  rw [real_signed_mean_split N Q s t P hP (Nat.sqrt X)]
  exact add_le_add (hs.trans (add_le_add le_rfl he)) hl

theorem real_signed_rest_count_mean_le {N : ℝ} {Q D X : ℕ}
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → p.Coprime Q)
    (hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, Int.toNat ((n : ℤ) + t) ≤ X) :
    classesMean N Q s.val
      (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (Int.toNat ((n : ℤ) + t)) : ℝ)) ≤
      (∑ p ∈ (LambertDigits.Foundations.Entropy.Remainder.outsideTo D inside X).filter
        (fun p => p ≤ Nat.sqrt X), 1 / (p : ℝ)) +
        2 * (Nat.sqrt X : ℝ) / (probe N Q s).card + 1 := by
  have he : classesMean N Q s.val
      (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (Int.toNat ((n : ℤ) + t)) : ℝ)) =
      classesMean N Q s.val
        (fun n => (integerDivisorCount (LambertDigits.Foundations.Entropy.Remainder.outsideTo D inside X) n t : ℝ)) := by
    unfold classesMean
    congr 1
    apply sum_congr rfl
    intro n hn
    dsimp only
    rw [integer_divisor_count_eq_to_nat _ _ _ (hpos n hn).le,
      LambertDigits.Foundations.Entropy.Remainder.remainder_count_eq_divisor_count inside
        (by have hz := hpos n hn; omega) (hX n hn)]
  rw [he]
  apply real_signed_mean_sharp hQ hN s t _ _ _ hpos hX
  · intro p hp
    exact (mem_filter.mp hp).2.1
  · intro p hp
    obtain ⟨hpX, hpP, hpD, hpI⟩ := mem_filter.mp hp
    exact hcop p hpP hpD hpI (by have hh := mem_range.mp hpX; omega)

theorem real_signed_rest_mean_le {f : ℕ → ℤ} {C N : ℝ} {Q D X : ℕ}
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → p.Coprime Q)
    (hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, Int.toNat ((n : ℤ) + t) ≤ X) :
    classesMean N Q s.val (fun n => |(activeRemainderSum f D inside ((n : ℤ) + t) : ℝ)|) ≤
      C * ((∑ p ∈ (LambertDigits.Foundations.Entropy.Remainder.outsideTo D inside X).filter
        (fun p => p ≤ Nat.sqrt X), 1 / (p : ℝ)) +
        2 * (Nat.sqrt X : ℝ) / (probe N Q s).card + 1) := by
  apply le_trans ?_ (mul_le_mul_of_nonneg_left
    (real_signed_rest_count_mean_le hQ hN s t inside hcop hpos hX) hC)
  unfold classesMean
  calc
    _ ≤ (∑ n ∈ initialClass N Q s.val,
        C * (LambertDigits.Foundations.Entropy.remainderCount D inside (Int.toNat ((n : ℤ) + t)) : ℝ)) /
        (initialClass N Q s.val).card := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum (fun n _ => abs_active_remainder_sum_le hbound D inside ((n : ℤ) + t))
    _ = _ := by rw [← mul_sum]; ring

/-- The actual signed weighted remainder inherits the existing logarithmic
Mertens budget without replacing the source or its normalization. -/
theorem real_signed_rest_mean_logarithmic {f : ℕ → ℤ} {C N : ℝ} {Q D X : ℕ}
    (hC : 0 ≤ C) (hbound : ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C)
    (hQ : 0 < Q) (hN : (Q : ℝ) ≤ N) (s : Fin Q) (t : ℤ)
    (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → p.Coprime Q)
    (hpos : ∀ n ∈ probe N Q s, 0 < (n : ℤ) + t)
    (hX : ∀ n ∈ probe N Q s, Int.toNat ((n : ℤ) + t) ≤ X)
    {R u lower : ℝ} (hR : 1 < R) (hu : 0 < u) (hlower : 2 ≤ lower)
    (hcut : 2 ≤ R ^ (1 / u)) (hcutroot : R ^ (1 / u) ≤ (Nat.sqrt X : ℝ))
    (hrootR : (Nat.sqrt X : ℝ) ≤ R)
    (hwindow : ∀ p : ℕ, p.Prime → p ≤ X → lower < (p : ℝ) →
      (p : ℝ) ≤ R ^ (1 / u) → p ∈ inside) :
    classesMean N Q s.val (fun n => |(activeRemainderSum f D inside ((n : ℤ) + t) : ℝ)|) ≤
      C * (Real.log (Real.log lower) + Real.log u +
        3 * LambertDigits.Foundations.Entropy.Remainder.mertensRemainderConstant +
        2 * (Nat.sqrt X : ℝ) / (probe N Q s).card + 1) := by
  have hmean := real_signed_rest_mean_le hC hbound hQ hN s t inside hcop hpos hX
  have hmass := LambertDigits.Foundations.Entropy.Remainder.remainder_reciprocal_mass_bound D X inside hR hu hlower
    hcut hcutroot hrootR hwindow
  exact hmean.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

#print axioms real_signed_rest_mean_logarithmic

end LambertDigits.Pisot.Transfer
