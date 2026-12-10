import LambertDigits.Digits.Laws.Arithmetic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit elementary first moment for the odd divisor mark

This is the binary specialization of Lemma.  The pointwise majorant is
`U(n) ≤ ∑_{d² ∣ n} τ(d)`.  Summation over multiples and the elementary finite
bound `∑_{1 ≤ d ≤ N} 1/d² ≤ 2` give the explicit constant four.
No prime-number theorem, sieve, density assumption, or zeta evaluation is used.
-/

namespace LambertDigits.Digits.Laws

open Finset

/-- The literal quotient definition agrees with the factorization complement. -/
theorem markU_eq_ordCompl (n : ℕ) :
    markU n = ordCompl[2] (LambertDigits.Digits.Foundation.BinaryObstruction.tau n) := by
  simp only [markU, vTau, Nat.factorization_def _ Nat.prime_two]

private theorem ordCompl_two_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ordCompl[2] (∏ i ∈ s, f i) = ∏ i ∈ s, ordCompl[2] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, Nat.ordCompl_mul, ih]

private theorem two_mul_add_one_le_triangle (r : ℕ) :
    2 * r + 1 ≤ ∑ j ∈ range (r + 1), (j + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [Finset.sum_range_succ]
      omega

private theorem ordCompl_succ_le_triangle (a : ℕ) :
    ordCompl[2] (a + 1) ≤ ∑ j ∈ range (a / 2 + 1), (j + 1) := by
  apply le_trans _ (two_mul_add_one_le_triangle (a / 2))
  have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hmod with h | h
  · have heq : a + 1 = 2 * (a / 2) + 1 := by omega
    exact (Nat.ordCompl_le (a + 1) 2).trans (by omega)
  · have heq : a + 1 = 2 * (a / 2 + 1) := by omega
    rw [heq]
    have htwo : ordCompl[2] (2 * (a / 2 + 1)) = ordCompl[2] (a / 2 + 1) := by
      simpa using Nat.ordCompl_self_pow_mul (a / 2 + 1) 1 Nat.prime_two
    rw [htwo]
    exact (Nat.ordCompl_le (a / 2 + 1) 2).trans (by omega)

private theorem sum_tau_divisors_factorization {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, LambertDigits.Digits.Foundation.BinaryObstruction.tau d) =
      n.factorization.prod (fun _ a => ∑ j ∈ range (a + 1), (j + 1)) := by
  let f : ArithmeticFunction ℕ := ArithmeticFunction.sigma 0 * ArithmeticFunction.zeta
  have hf : f.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_sigma.mul ArithmeticFunction.isMultiplicative_zeta
  have heq : (∑ d ∈ n.divisors, LambertDigits.Digits.Foundation.BinaryObstruction.tau d) = f n := by
    rw [show f n = ∑ d ∈ n.divisors, ArithmeticFunction.sigma 0 d from
      ArithmeticFunction.mul_zeta_apply]
    simp only [LambertDigits.Digits.Foundation.BinaryObstruction.tau, ArithmeticFunction.sigma_zero_apply]
  rw [heq, hf.multiplicative_factorization _ hn]
  unfold Finsupp.prod
  apply prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors
    (by simpa only [Nat.support_factorization] using hp)
  change (ArithmeticFunction.sigma 0 * ArithmeticFunction.zeta) (p ^ n.factorization p) = _
  rw [ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hprime]
  apply sum_congr rfl
  intro j hj
  exact ArithmeticFunction.sigma_zero_apply_prime_pow hprime

/-- The square-divisor majorant, before averaging. -/
theorem markU_le_square_divisor_tau {n : ℕ} (hn : n ≠ 0) :
    markU n ≤ ∑ d ∈ (Nat.floorRoot 2 n).divisors, LambertDigits.Digits.Foundation.BinaryObstruction.tau d := by
  have hroot : Nat.floorRoot 2 n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩
  rw [markU_eq_ordCompl, LambertDigits.Digits.Foundation.BinaryObstruction.tau, Nat.card_divisors hn,
    ordCompl_two_prod, sum_tau_divisors_factorization hroot,
    Nat.factorization_floorRoot, Finsupp.floorDiv_def]
  rw [Finsupp.prod_mapRange_index
    (h := fun (_ : ℕ) (a : ℕ) => ∑ j ∈ range (a + 1), (j + 1)) (by intro p; simp)]
  simp only [Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_le_prod' fun p _ => ordCompl_succ_le_triangle _

private theorem root_divisors_eq_filter {n N : ℕ} (hn : n ∈ Ioc 0 N) :
    (Nat.floorRoot 2 n).divisors = (Ioc 0 N).filter (fun d => d ^ 2 ∣ n) := by
  have hn0 : n ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
  have hroot : Nat.floorRoot 2 n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn0⟩
  ext d
  rw [Nat.mem_divisors, and_iff_left hroot, ← Nat.pow_dvd_iff_dvd_floorRoot,
    mem_filter, mem_Ioc]
  constructor
  · intro hd
    have hd0 : d ≠ 0 := by intro h; simp [h] at hd; exact hn0 hd
    have hsq : d ^ 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    have hdle : d ≤ d ^ 2 := by nlinarith [Nat.pos_of_ne_zero hd0]
    exact ⟨⟨Nat.pos_of_ne_zero hd0, hdle.trans (hsq.trans (mem_Ioc.mp hn).2)⟩, hd⟩
  · exact fun h => h.2

private theorem sum_inv_sq_le_two_sub_inv (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - (N : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le N)]
      have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hstep : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤
          1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        calc
          _ ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1)) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          _ = _ := by field_simp; ring
      simp only [Nat.cast_add, Nat.cast_one, ← one_div] at ih ⊢
      linarith

/-- A finite reciprocal-square estimate with no use of the value of ζ(2). -/
theorem sum_inv_sq_le_two (N : ℕ) :
    (∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
  by_cases hN : N = 0
  · simp [hN]
  · exact (sum_inv_sq_le_two_sub_inv N (Nat.one_le_iff_ne_zero.mpr hN)).trans
      (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N)))

private theorem divisors_eq_Ioc_filter {n N : ℕ} (hn : n ∈ Ioc 0 N) :
    n.divisors = (Ioc 0 N).filter (fun d => d ∣ n) := by
  have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
  ext d
  constructor
  · intro hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans
        (mem_Ioc.mp hn).2⟩, Nat.dvd_of_mem_divisors hd⟩
  · intro hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn0⟩

private def divisorPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun p => p.2 ∣ p.1)

/-- A finite form of the elementary convolution estimate for `τ(d)/d²`. -/
theorem sum_tau_div_sq_le_four (N : ℕ) :
    (∑ d ∈ Ioc 0 N, (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) / (d : ℝ) ^ 2) ≤ 4 := by
  classical
  let F : ℕ × ℕ → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  let g : ℕ × ℕ → ℝ := fun p => (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)
  have hinj : Set.InjOn F (divisorPairs N : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    have ha : p.2 = q.2 := congrArg Prod.fst heq
    have hb : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd heq
    have hpdiv : p.2 ∣ p.1 := (mem_filter.mp hp).2
    have hqdiv : q.2 ∣ q.1 := (mem_filter.mp hq).2
    apply Prod.ext
    · calc
        p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpdiv).symm
        _ = q.2 * (q.1 / q.2) := congrArg₂ Nat.mul ha hb
        _ = q.1 := Nat.mul_div_cancel' hqdiv
    · exact ha
  have hsubset : (divisorPairs N).image F ⊆ (Ioc 0 N) ×ˢ (Ioc 0 N) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hpp, hdvd⟩ := mem_filter.mp hp
    obtain ⟨hn, ha⟩ := mem_product.mp hpp
    have hle : p.2 ≤ p.1 := Nat.le_of_dvd (mem_Ioc.mp hn).1 hdvd
    exact mem_product.mpr ⟨ha, mem_Ioc.mpr
      ⟨Nat.div_pos hle (mem_Ioc.mp ha).1,
        (Nat.div_le_self _ _).trans (mem_Ioc.mp hn).2⟩⟩
  have hweight (p : ℕ × ℕ) (hp : p ∈ divisorPairs N) :
      (1 : ℝ) / (p.1 : ℝ) ^ 2 = g (F p) := by
    have hdvd : p.2 ∣ p.1 := (mem_filter.mp hp).2
    have heq : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    change (1 : ℝ) / (p.1 : ℝ) ^ 2 =
      (1 / (p.2 : ℝ) ^ 2) * (1 / ((p.1 / p.2 : ℕ) : ℝ) ^ 2)
    calc
      _ = 1 / ((p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ)) ^ 2 := by rw [← heq]
      _ = _ := by rw [mul_pow, one_div_mul_one_div]
  calc
    (∑ d ∈ Ioc 0 N, (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) / (d : ℝ) ^ 2) =
        ∑ d ∈ Ioc 0 N, ∑ _a ∈ d.divisors, (1 : ℝ) / (d : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro d hd
      simp [LambertDigits.Digits.Foundation.BinaryObstruction.tau, div_eq_mul_inv]
    _ = ∑ p ∈ divisorPairs N, (1 : ℝ) / (p.1 : ℝ) ^ 2 := by
      rw [divisorPairs, sum_filter, sum_product]
      apply sum_congr rfl
      intro d hd
      rw [divisors_eq_Ioc_filter hd, sum_filter]
    _ = ∑ p ∈ divisorPairs N, g (F p) := sum_congr rfl hweight
    _ = ∑ q ∈ (divisorPairs N).image F, g q := (sum_image hinj).symm
    _ ≤ ∑ q ∈ (Ioc 0 N) ×ˢ (Ioc 0 N), g q :=
      sum_le_sum_of_subset_of_nonneg hsubset (by intro q hq hnot; dsimp [g]; positivity)
    _ = (∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) ^ 2) ^ 2 := by
      rw [sum_product]
      simp only [g, ← mul_sum, ← sum_mul, pow_two]
    _ ≤ 4 := by
      have h := sum_inv_sq_le_two N
      have hpos : 0 ≤ ∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) ^ 2 :=
        sum_nonneg (by intro d hd; positivity)
      nlinarith

private theorem card_multiples_Ioc (N d : ℕ) :
    ((Ioc 0 N).filter (fun n => d ∣ n)).card = N / d := by
  have heq : (Ioc 0 N).filter (fun n => d ∣ n) =
      (range (N + 1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_range]
    omega
  rw [heq]
  exact Nat.card_multiples' N d

/-- Lemma, binary divisor marks: an unconditional, explicit prefix bound.
-/
theorem sum_markU_le_four_mul (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (markU n : ℝ)) ≤ 4 * (N : ℝ) := by
  classical
  calc
    (∑ n ∈ Ioc 0 N, (markU n : ℝ)) ≤
        ∑ n ∈ Ioc 0 N, ∑ d ∈ (Nat.floorRoot 2 n).divisors,
          (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast markU_le_square_divisor_tau (mem_Ioc.mp hn).1.ne'
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N,
        if d ^ 2 ∣ n then (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [root_divisors_eq_filter hn, sum_filter]
    _ = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        if d ^ 2 ∣ n then (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) else 0 := sum_comm
    _ = ∑ d ∈ Ioc 0 N, (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, card_multiples_Ioc, mul_comm]
    _ ≤ ∑ d ∈ Ioc 0 N, (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) * ((N : ℝ) / (d : ℝ) ^ 2) := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      apply (le_div_iff₀ (pow_pos hdpos 2)).mpr
      exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
    _ = (N : ℝ) * (∑ d ∈ Ioc 0 N, (LambertDigits.Digits.Foundation.BinaryObstruction.tau d : ℝ) / (d : ℝ) ^ 2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ (N : ℝ) * 4 := mul_le_mul_of_nonneg_left (sum_tau_div_sq_le_four N) (Nat.cast_nonneg _)
    _ = 4 * (N : ℝ) := mul_comm _ _

end LambertDigits.Digits.Laws
