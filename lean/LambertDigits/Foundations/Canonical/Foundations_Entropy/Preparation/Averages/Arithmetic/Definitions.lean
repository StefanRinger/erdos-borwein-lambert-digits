import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Additive arithmetic functions and their digit series

Faithful definitions for Theorems. The value at zero is irrelevant:
additivity is required only on positive arguments, and the series starts at one.
The examples use Mathlib's `ArithmeticFunction.cardFactors` and
`ArithmeticFunction.cardDistinctFactors` directly.
-/

open ArithmeticFunction

namespace LambertDigits.Averages

/-- Additivity on coprime positive arguments, as in Theorems.
-/
def IsArithmeticAdditive (f : ℕ → ℤ) : Prop :=
  ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n

/-- Complete additivity on positive arguments, as in Theorem.
-/
def IsCompletelyAdditive (f : ℕ → ℤ) : Prop :=
  ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n

/-- Uniform prime-power growth hypothesis of Theorem.
-/
def PrimePowerBound (f : ℕ → ℤ) (M : ℝ) : Prop :=
  ∀ (p k : ℕ), p.Prime → 1 ≤ k → |(f (p ^ k) : ℝ)| ≤ M * k

/-- Uniform prime bound for the completely additive case of Theorem.
-/
def PrimeBound (f : ℕ → ℤ) (M : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ M

/-- Complete additivity implies arithmetic additivity.
-/
theorem IsCompletelyAdditive.isArithmeticAdditive {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) : IsArithmeticAdditive f :=
  fun hm hn _ => hf hm hn

/-- An additive arithmetic function vanishes at one.
-/
theorem IsArithmeticAdditive.map_one {f : ℕ → ℤ} (hf : IsArithmeticAdditive f) :
    f 1 = 0 := by
  have h := hf (m := 1) (n := 1) one_ne_zero one_ne_zero (by simp)
  norm_num at h
  omega

/-- Complete additivity determines every positive power from its base.
-/
theorem IsCompletelyAdditive.map_pow {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    {n : ℕ} (hn : n ≠ 0) (k : ℕ) : f (n ^ k) = k * f n := by
  induction k with
  | zero => simp [IsArithmeticAdditive.map_one hf.isArithmeticAdditive]
  | succ k ih =>
    rw [pow_succ, hf (pow_ne_zero k hn) hn, ih]
    push_cast
    ring

/-- Complete additivity turns a finite product of positive integers into a sum. -/
theorem IsCompletelyAdditive.map_prod {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    {ι : Type*} (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, g i ≠ 0) :
    f (∏ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsArithmeticAdditive.map_one hf.isArithmeticAdditive]
  | @insert a s ha ih =>
    have ha0 := hg a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      hf ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

/-- Prime-factorization expansion of a completely additive function.
-/
theorem IsCompletelyAdditive.eq_sum_primeFactors {f : ℕ → ℤ}
    (hf : IsCompletelyAdditive f) {n : ℕ} (hn : n ≠ 0) :
    f n = ∑ p ∈ n.primeFactors, (n.factorization p : ℤ) * f p := by
  calc f n = f (∏ p ∈ n.primeFactors, p ^ n.factorization p) := by
        rw [← Nat.prod_primeFactors_pow_factorization hn]
    _ = ∑ p ∈ n.primeFactors, f (p ^ n.factorization p) :=
        hf.map_prod _ _ (fun p hp =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℤ) * f p := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hf.map_pow (Nat.prime_of_mem_primeFactors hp).ne_zero _

/-- The prime bound implies the prime-power hypothesis for completely additive functions. -/
theorem IsCompletelyAdditive.primePowerBound {f : ℕ → ℤ} (hf : IsCompletelyAdditive f)
    {M : ℝ} (hM : PrimeBound f M) : PrimePowerBound f M := by
  intro p k hp _
  rw [hf.map_pow hp.ne_zero]
  push_cast
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM p hp) (Nat.cast_nonneg k)

/-- The canonical positive-index digit series `α_{f,B} = ∑_{n≥1} f(n)/B^n`. -/
noncomputable def additiveSeries (B : ℕ) (f : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)

/-- The integer-valued function Ω used in the paper, from Mathlib's prime-factor count. -/
def bigOmega (n : ℕ) : ℤ := cardFactors n

/-- The integer-valued function ω used in the paper, from Mathlib's distinct-factor count. -/
def littleOmega (n : ℕ) : ℤ := cardDistinctFactors n

/-- The Ω constant in base `B`, with the exact series required in Theorem.
-/
noncomputable def bigOmegaSeries (B : ℕ) : ℝ := additiveSeries B bigOmega

/-- The ω constant in base `B`, with the exact series required in Theorem.
-/
noncomputable def littleOmegaSeries (B : ℕ) : ℝ := additiveSeries B littleOmega

/-- Ω is completely additive on positive arguments (Theorem specialization).
-/
theorem bigOmega_isCompletelyAdditive : IsCompletelyAdditive bigOmega := by
  intro m n hm hn
  simp [bigOmega, cardFactors_mul hm hn]

/-- ω is additive on coprime positive arguments (Theorem specialization).
-/
theorem littleOmega_isArithmeticAdditive : IsArithmeticAdditive littleOmega := by
  intro m n _ _ hmn
  simp [littleOmega, cardDistinctFactors_mul hmn]

/-- Ω has prime bound one (Theorem specialization).
-/
theorem bigOmega_primeBound : PrimeBound bigOmega 1 := by
  intro p hp
  simp [bigOmega, cardFactors_apply_prime hp]

/-- Ω satisfies the prime-power growth hypothesis with constant one. -/
theorem bigOmega_primePowerBound : PrimePowerBound bigOmega 1 :=
  bigOmega_isCompletelyAdditive.primePowerBound bigOmega_primeBound

/-- ω satisfies the prime-power growth hypothesis with constant one. -/
theorem littleOmega_primePowerBound : PrimePowerBound littleOmega 1 := by
  intro p k hp hk
  simp only [littleOmega, cardDistinctFactors_apply_prime_pow hp (by omega : k ≠ 0)]
  norm_cast
  simpa using hk

/-- An elementary growth bound for Ω, used to justify the series in Theorem.
-/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ cardFactors n ≤ n := by
  refine Nat.recOnMul (motive := fun n => n ≠ 0 → 2 ^ cardFactors n ≤ n)
    ?_ ?_ ?_ ?_ n hn
  · simp
  · simp
  · intro p hp _
    simpa [cardFactors_apply_prime hp] using hp.two_le
  · intro a b ha hb hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    rw [cardFactors_mul ha0 hb0, pow_add]
    exact Nat.mul_le_mul (ha ha0) (hb hb0)

/-- A coarse linear bound for Ω suffices for convergence of the digit series. -/
theorem cardFactors_le_self (n : ℕ) : cardFactors n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Nat.lt_two_pow_self : cardFactors n < 2 ^ cardFactors n).le.trans
      (two_pow_cardFactors_le hn)

/-- Prime-power control gives an additive function's pointwise Ω bound.
-/
theorem IsArithmeticAdditive.abs_le_mul_cardFactors {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM : PrimePowerBound f M)
    {n : ℕ} (hn : n ≠ 0) : |(f n : ℝ)| ≤ M * cardFactors n := by
  refine Nat.recOnPrimeCoprime
    (motive := fun n => n ≠ 0 → |(f n : ℝ)| ≤ M * cardFactors n) ?_ ?_ ?_ n hn
  · simp
  · intro p k hp _
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hf.map_one]
    · simpa [cardFactors_apply_prime_pow hp] using hM p k hp (by omega)
  · intro a b ha hb hab hfa hfb _
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [hf ha0 hb0 hab, Int.cast_add, cardFactors_mul ha0 hb0, Nat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hfa ha0) (hfb hb0))

/-- Coarse linear growth of an additive function under the paper's prime-power hypothesis. -/
theorem IsArithmeticAdditive.abs_le_mul_self {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    {n : ℕ} (hn : n ≠ 0) : |(f n : ℝ)| ≤ M * n := by
  exact (hf.abs_le_mul_cardFactors hM hn).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast cardFactors_le_self n) hM0)

/-- Absolute convergence of the series defining `α_{f,B}` under Theorem's hypotheses.
-/
theorem IsArithmeticAdditive.summable_series {f : ℕ → ℤ}
    (hf : IsArithmeticAdditive f) {M : ℝ} (hM0 : 0 ≤ M) (hM : PrimePowerBound f M)
    {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (f (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) := by
  have hb1 : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hb0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have hr : ‖(B : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hb0)]
    exact inv_lt_one_of_one_lt₀ hb1
  have hs : Summable (fun n : ℕ => (n : ℝ) * (B : ℝ)⁻¹ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hshift := (summable_nat_add_iff 1).2 (hs.mul_left M)
  refine hshift.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hb0 _)]
  calc |(f (n + 1) : ℝ)| / (B : ℝ) ^ (n + 1)
      ≤ (M * (n + 1 : ℕ)) / (B : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right (hf.abs_le_mul_self hM0 hM (by omega))
          (pow_nonneg hb0 _)
    _ = M * ((n + 1 : ℕ) * (B : ℝ)⁻¹ ^ (n + 1)) := by
      rw [div_eq_mul_inv, inv_pow]
      ring

/-- Absolute convergence of the Ω series in every integer base at least two. -/
theorem summable_bigOmegaSeries {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (bigOmega (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) :=
  IsArithmeticAdditive.summable_series bigOmega_isCompletelyAdditive.isArithmeticAdditive
    zero_le_one bigOmega_primePowerBound hB

/-- Absolute convergence of the ω series in every integer base at least two. -/
theorem summable_littleOmegaSeries {B : ℕ} (hB : 2 ≤ B) :
    Summable (fun n : ℕ => (littleOmega (n + 1) : ℝ) / (B : ℝ) ^ (n + 1)) :=
  littleOmega_isArithmeticAdditive.summable_series zero_le_one littleOmega_primePowerBound hB

end LambertDigits.Averages
