import LambertDigits.Arithmetic.Model.Deletion
import LambertDigits.Arithmetic.Model.Positions

/-!
# Finite costs of the exceptional events

All bounds in this file are finite inequalities on the actual integers or
residue classes.  The capped small part is `gcd Q (s+t)`.  In particular the
zero residue keeps its probability weight.  The estimates use the proved
moment (3.32); they do not transfer an independence assertion to a larger
modulus.
-/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

theorem OmegaIn_eq_factorization_sum (A : Set ℕ) (n : ℕ) :
    OmegaIn A n = n.factorization.sum (fun p v => if p ∈ A then v else 0) := by
  simp only [OmegaIn, Finsupp.sum, Nat.support_factorization, sum_filter]

theorem OmegaIn_mul (A : Set ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    OmegaIn A (a * b) = OmegaIn A a + OmegaIn A b := by
  simp only [OmegaIn_eq_factorization_sum, Nat.factorization_mul ha hb]
  apply Finsupp.sum_add_index'
  · intro p
    split_ifs <;> rfl
  · intro p u v
    split_ifs <;> simp

theorem OmegaIn_le_of_dvd (A : Set ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) : OmegaIn A a ≤ OmegaIn A b := by
  have hfac := (Nat.factorization_le_iff_dvd ha hb).mpr hab
  have hsub : a.primeFactors.filter (fun p => p ∈ A) ⊆
      b.primeFactors.filter (fun p => p ∈ A) := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primeFactors_mono hab hb (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩
  unfold OmegaIn
  calc
    _ ≤ ∑ p ∈ a.primeFactors.filter (fun p => p ∈ A), b.factorization p :=
      sum_le_sum fun p _ => hfac p
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Nat.zero_le _)

theorem OmegaIn_gcd_le (A : Set ℕ) {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) :
    OmegaIn A (Nat.gcd Q n) ≤ OmegaIn A n :=
  OmegaIn_le_of_dvd A (Nat.gcd_pos_of_pos_left n hQ).ne' hn.ne' (Nat.gcd_dvd_right Q n)

theorem sum_Icc_one_eq_range_add_one {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (Q : ℕ) :
    (∑ n ∈ Icc 1 Q, f n) = ∑ s ∈ range Q, f (s + 1) := by
  have hs : Icc 1 Q = Ico 1 (Q + 1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hs, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  apply sum_congr rfl
  intro s hs
  congr 1
  omega

/-- A prime set supported below `D` has a moment depending on `D`, even
when the integer sample extends to a much larger cutoff. -/
theorem moment_prefix_bounded_primes_le (A : Set ℕ) (D N : ℕ) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) :
    (∑ n ∈ Icc 1 N, z ^ OmegaIn A n) ≤
      (N : ℝ) * exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hsub : N.primesLE.filter (fun p => p ∈ A) ⊆ D.primesLE := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact Nat.mem_primesLE.mpr ⟨hA p hpp (mem_filter.mp hp).2, hpp⟩
  have hsum : (∑ p ∈ N.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹) ≤
      ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (moment_prefix_nat_le A hz1 hz2 N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hz1)]

theorem gcd_moment_periodic (A : Set ℕ) (z : ℝ) (Q n : ℕ) :
    z ^ OmegaIn A (Nat.gcd Q (n + Q)) = z ^ OmegaIn A (Nat.gcd Q n) := by
  rw [Nat.gcd_add_self_right]

/-- Uniform moment of the literal capped small part.  This follows by a
shift to `1,…,Q` and divisor monotonicity, without any CRT independence. -/
theorem residueAverage_capped_moment_le (A : Set ℕ) {Q D : ℕ} (hQ : 0 < Q)
    {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) (t : ℕ) :
    residueAverage Q (fun s => z ^ OmegaIn A (Nat.gcd Q (s + t))) ≤
      exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  let f : ℕ → ℝ := fun n => z ^ OmegaIn A (Nat.gcd Q n)
  have hs : (∑ s ∈ range Q, f (s + t)) = ∑ n ∈ Icc 1 Q, f n := by
    rw [sum_Icc_one_eq_range_add_one]
    rw [sum_periodic_block Q f (fun n => gcd_moment_periodic A z Q n) t,
      sum_periodic_block Q f (fun n => gcd_moment_periodic A z Q n) 1]
  have hsum : (∑ n ∈ Icc 1 Q, f n) ≤ ∑ n ∈ Icc 1 Q, z ^ OmegaIn A n := by
    apply sum_le_sum
    intro n hn
    exact pow_le_pow_right₀ hz1 (OmegaIn_gcd_le A hQ (mem_Icc.mp hn).1)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  unfold residueAverage
  change (∑ s ∈ range Q, f (s + t)) / (Q : ℝ) ≤ _
  rw [hs]
  apply (div_le_iff₀ hQr).mpr
  exact (hsum.trans (moment_prefix_bounded_primes_le A D Q hz1 hz2 hA)).trans_eq
    (mul_comm _ _)

/-- Exponential Markov with a real cap, retaining every original class. -/
theorem residueAverage_capped_tail_le (A : Set ℕ) {Q D : ℕ} (hQ : 0 < Q)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) (t : ℕ) (B : ℝ) :
    residueAverage Q (fun s =>
      if B < (OmegaIn A (Nat.gcd Q (s + t)) : ℝ) then (1 : ℝ) else 0) ≤
      z ^ (-B) * exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  have hQr : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hsum : (∑ s ∈ range Q,
      if B < (OmegaIn A (Nat.gcd Q (s + t)) : ℝ) then (1 : ℝ) else 0) ≤
      z ^ (-B) * ∑ s ∈ range Q, z ^ OmegaIn A (Nat.gcd Q (s + t)) := by
    rw [mul_sum]
    exact sum_le_sum fun s _ => by
      simpa only [mul_one] using
        omega_deletion_le (b := 1) (k := OmegaIn A (Nat.gcd Q (s + t)))
          (B := B) (by norm_num) hz1
  unfold residueAverage at *
  calc
    _ ≤ (z ^ (-B) * ∑ s ∈ range Q, z ^ OmegaIn A (Nat.gcd Q (s + t))) / Q :=
      div_le_div_of_nonneg_right hsum hQr
    _ = z ^ (-B) * residueAverage Q (fun s => z ^ OmegaIn A (Nat.gcd Q (s + t))) :=
      by simp only [residueAverage, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (residueAverage_capped_moment_le A hQ hz1.le hz2 hA t) (by positivity)

theorem momentReciprocalAF_mul (f g : ArithmeticFunction ℝ) :
    momentReciprocalAF (f * g) = momentReciprocalAF f * momentReciprocalAF g := by
  ext n
  rw [momentReciprocalAF_apply, ArithmeticFunction.mul_apply, sum_div,
    ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro x hx
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
  simp only [momentReciprocalAF_apply]
  rw [← hprod, Nat.cast_mul, div_mul_div_comm]

theorem convolution_prefix_le (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * g) n) ≤
      (∑ n ∈ Ioc 0 N, f n) * ∑ n ∈ Ioc 0 N, g n := by
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
  calc
    _ ≤ ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N, f x.1 * g x.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => mul_nonneg (hf _) (hg _))
    _ = _ := by rw [sum_product, sum_mul]; apply sum_congr rfl; intro n hn; rw [mul_sum]

/-- The reciprocal power moment is bounded by one harmonic factor times
the divisor-coefficient moment.  This gives exactly the logarithmic
exponent needed in `eq:arith-deletion`. -/
theorem power_reciprocal_prefix_le (A : Set ℕ) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2) (D : ℕ) :
    (∑ d ∈ Icc 1 D, z ^ OmegaIn A d / (d : ℝ)) ≤
      exp ((z - 1) * ∑ p ∈ D.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
        momentError z) * (∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) := by
  let U : ℕ → ℕ → ℝ := fun p a => momentIncrement (momentLocalBase A z p) a
  let f := momentReciprocalAF (momentProfileAF U)
  let g := momentReciprocalAF (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hf : ∀ n, 0 ≤ f n := momentReciprocalAF_nonneg
    (momentProfileAF_nonneg U (fun p a =>
      momentIncrement_nonneg (momentLocalBase_ge_one A hz1 p) a))
  have hg : ∀ n, 0 ≤ g n := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg n)
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
    split_ifs <;> norm_num
  have hI : Icc 1 D = Ioc 0 D := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  have hp : (∑ d ∈ Icc 1 D, z ^ OmegaIn A d / (d : ℝ)) =
      ∑ d ∈ Ioc 0 D, (f * g) d := by
    rw [hI]
    apply sum_congr rfl
    intro d hd
    rw [moment_power_profile_eq A z (ne_of_gt (mem_Ioc.mp hd).1),
      moment_divisor_expansion]
    exact congrArg (fun h : ArithmeticFunction ℝ => h d)
      (momentReciprocalAF_mul (momentProfileAF U) ArithmeticFunction.zeta)
  have hgSum : (∑ d ∈ Ioc 0 D, g d) = ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ := by
    rw [hI]
    apply sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := ne_of_gt (mem_Ioc.mp hd).1
    simp [g, momentReciprocalAF, ArithmeticFunction.zeta_apply, hd0]
  rw [hp]
  calc
    _ ≤ (∑ d ∈ Ioc 0 D, f d) * ∑ d ∈ Ioc 0 D, g d :=
      convolution_prefix_le f g hf hg D
    _ ≤ exp ((z - 1) * ∑ p ∈ D.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
        momentError z) * (∑ d ∈ Ioc 0 D, g d) :=
      mul_le_mul_of_nonneg_right (moment_reciprocal_prefix_le A hz1 hz2 D)
        (sum_nonneg fun d _ => hg d)
    _ = _ := by rw [hgSum]

theorem sum_Icc_filter_dvd (f : ℕ → ℝ) (Q : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ (Icc 1 Q).filter (fun n => d ∣ n), f n) =
      ∑ a ∈ Icc 1 (Q / d), f (d * a) := by
  have hs : (Icc 1 Q).filter (fun n => d ∣ n) =
      (Icc 1 (Q / d)).image (fun a => d * a) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn1, hnQ⟩, ⟨a, rfl⟩⟩
      refine ⟨a, ⟨?_, ?_⟩, rfl⟩
      · nlinarith
      · apply (Nat.le_div_iff_mul_le hd).mpr
        simpa only [Nat.mul_comm] using hnQ
    · rintro ⟨a, ⟨ha1, haQ⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d a⟩
      · nlinarith
      · have hh := (Nat.le_div_iff_mul_le hd).mp haQ
        simpa only [Nat.mul_comm] using hh
  rw [hs, sum_image]
  intro a ha b hb h
  exact Nat.eq_of_mul_eq_mul_left hd h

/-- Conditional moment on one divisibility event, with no coprimality
or independence premise. -/
theorem divisibility_capped_moment_le (A : Set ℕ) {Q D d : ℕ}
    (hQ : 0 < Q) (hd : 0 < d) (hdQ : d ∣ Q) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) :
    (∑ n ∈ (Icc 1 Q).filter (fun n => d ∣ n), z ^ OmegaIn A (Nat.gcd Q n)) ≤
      z ^ OmegaIn A d * ((Q : ℝ) / d) *
        exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  calc
    _ ≤ ∑ n ∈ (Icc 1 Q).filter (fun n => d ∣ n), z ^ OmegaIn A n := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_right₀ hz1
        (OmegaIn_gcd_le A hQ (mem_Icc.mp (mem_filter.mp hn).1).1)
    _ = ∑ a ∈ Icc 1 (Q / d), z ^ OmegaIn A (d * a) := sum_Icc_filter_dvd _ Q hd
    _ = z ^ OmegaIn A d * ∑ a ∈ Icc 1 (Q / d), z ^ OmegaIn A a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [OmegaIn_mul A hd.ne' (ne_of_gt (mem_Icc.mp ha).1), pow_add]
    _ ≤ z ^ OmegaIn A d *
        (((Q / d : ℕ) : ℝ) * exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ +
          momentError z)) :=
      mul_le_mul_of_nonneg_left (moment_prefix_bounded_primes_le A D (Q / d) hz1 hz2 hA)
        (by positivity)
    _ = _ := by
      rw [Nat.cast_div hdQ (by exact_mod_cast hd.ne')]
      ring

theorem sum_wordMultiplicity_mul (ds S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ S, (wordMultiplicity ds n : ℝ) * f n) =
      ∑ d ∈ ds, ∑ n ∈ S.filter (fun n => d ∣ n), f n := by
  simp_rw [wordMultiplicity_eq_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  split_ifs <;> simp

/-- The precise finite weighted moment before estimating the divisor sum. -/
theorem residueAverage_weighted_capped_moment_le (A : Set ℕ) {Q D : ℕ}
    (hQ : 0 < Q) (ds : Finset ℕ) (hds : ∀ d ∈ ds, 0 < d ∧ d ∣ Q)
    {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) (t : ℕ) :
    residueAverage Q (fun s => (wordMultiplicity ds (s + t) : ℝ) *
      z ^ OmegaIn A (Nat.gcd Q (s + t))) ≤
        exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) *
          ∑ d ∈ ds, z ^ OmegaIn A d / (d : ℝ) := by
  let f : ℕ → ℝ := fun n => (wordMultiplicity ds n : ℝ) * z ^ OmegaIn A (Nat.gcd Q n)
  have hp (n : ℕ) : f (n + Q) = f n := by
    dsimp only [f]
    rw [wordMultiplicity_periodic (fun d hd => (hds d hd).2), Nat.gcd_add_self_right]
  have hs : (∑ s ∈ range Q, f (s + t)) = ∑ n ∈ Icc 1 Q, f n := by
    rw [sum_Icc_one_eq_range_add_one, sum_periodic_block Q f hp t,
      sum_periodic_block Q f hp 1]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  unfold residueAverage
  change (∑ s ∈ range Q, f (s + t)) / (Q : ℝ) ≤ _
  rw [hs]
  dsimp only [f]
  rw [sum_wordMultiplicity_mul, sum_div, mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (z ^ OmegaIn A d * ((Q : ℝ) / d) *
        exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z)) / Q :=
      div_le_div_of_nonneg_right
        (divisibility_capped_moment_le A hQ (hds d hd).1 (hds d hd).2 hz1 hz2 hA) hQr.le
    _ = _ := by field_simp

/-- A completely explicit form of the weighted moment used in the second
deletion rule.  At `z=3/2`, Mertens turns this into `O((log D)^2)`. -/
theorem residueAverage_weighted_capped_moment_bound (A : Set ℕ) {Q D : ℕ}
    (hQ : 0 < Q) (ds : Finset ℕ) (hds : ds ⊆ Icc 1 D)
    (hdiv : ∀ d ∈ ds, d ∣ Q) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) (t : ℕ) :
    residueAverage Q (fun s => (wordMultiplicity ds (s + t) : ℝ) *
      z ^ OmegaIn A (Nat.gcd Q (s + t))) ≤
        exp (2 * ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z)) *
          (1 + Real.log D) := by
  let C := exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z)
  have hC : 0 ≤ C := (exp_pos _).le
  have hs : (∑ d ∈ ds, z ^ OmegaIn A d / (d : ℝ)) ≤
      C * ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ d ∈ Icc 1 D, z ^ OmegaIn A d / (d : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hds (fun d _ _ => by positivity)
      _ ≤ exp ((z - 1) * ∑ p ∈ D.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
          momentError z) * (∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) :=
        power_reciprocal_prefix_le A hz1 hz2 D
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun d _ => by positivity)
        apply exp_le_exp.mpr
        have hh : (∑ p ∈ D.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹) ≤
            ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => by positivity)
        linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz1)]
  calc
    _ ≤ C * ∑ d ∈ ds, z ^ OmegaIn A d / (d : ℝ) :=
      residueAverage_weighted_capped_moment_le A hQ ds
        (fun d hd => ⟨(mem_Icc.mp (hds hd)).1, hdiv d hd⟩) hz1 hz2 hA t
    _ ≤ C * (C * ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hs hC
    _ = exp (2 * ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z)) *
        ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ := by
      dsimp only [C]
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log D

/-- Finite version of both terms in `eq:arith-deletion`, with all constants
and the real caps displayed. -/
theorem residueAverage_deletion_cost_le (A : Set ℕ) {Q D : ℕ}
    (hQ : 0 < Q) (hD : 0 < D) (ds : Finset ℕ) (hds : ds ⊆ Ioc (D / 2) D)
    (hdiv : ∀ d ∈ ds, d ∣ Q) {z m B : ℝ} (hz1 : 1 < z) (hz2 : z < 2)
    (hm : 0 < m) (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) (t : ℕ) :
    residueAverage Q (fun s =>
      if m < (wordMultiplicity ds (s + t) : ℝ) ∨
          B < (OmegaIn A (Nat.gcd Q (s + t)) : ℝ)
      then (wordMultiplicity ds (s + t) : ℝ) else 0) ≤
        4 * (1 + Real.log D) / m + z ^ (-B) *
          (exp (2 * ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z)) *
            (1 + Real.log D)) := by
  have hds' : ds ⊆ Icc 1 D := by
    intro d hd
    have hh := mem_Ioc.mp (hds hd)
    exact mem_Icc.mpr ⟨by omega, hh.2⟩
  have hloc : residueAverage Q (fun s =>
      if m < (wordMultiplicity ds (s + t) : ℝ) ∨
          B < (OmegaIn A (Nat.gcd Q (s + t)) : ℝ)
      then (wordMultiplicity ds (s + t) : ℝ) else 0) ≤
        residueAverage Q (fun s => (wordMultiplicity ds (s + t) : ℝ) ^ 2) / m +
          z ^ (-B) * residueAverage Q (fun s => (wordMultiplicity ds (s + t) : ℝ) *
            z ^ OmegaIn A (Nat.gcd Q (s + t))) := by
    unfold residueAverage
    calc
      _ ≤ (∑ s ∈ range Q, ((wordMultiplicity ds (s + t) : ℝ) ^ 2 / m +
          z ^ (-B) * (wordMultiplicity ds (s + t) : ℝ) *
            z ^ OmegaIn A (Nat.gcd Q (s + t)))) / Q :=
        div_le_div_of_nonneg_right
          (sum_le_sum fun s _ => deletion_union_le (Nat.cast_nonneg _) hm hz1)
          (Nat.cast_nonneg Q)
      _ = _ := by
        rw [sum_add_distrib, ← sum_div]
        simp_rw [mul_assoc]
        rw [← mul_sum]
        ring
  refine hloc.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right
      (residueAverage_wordMultiplicity_sq_le hD hQ ds hds hdiv t) hm.le
  · exact mul_le_mul_of_nonneg_left
      (residueAverage_weighted_capped_moment_bound A hQ ds hds' hdiv hz1.le hz2 hA t)
      (by positivity)

theorem finite_union_indicator_le {α : Type*} (T : Finset α) (P : α → Prop) :
    (if ∃ t ∈ T, P t then (1 : ℝ) else 0) ≤ ∑ t ∈ T, if P t then (1 : ℝ) else 0 := by
  by_cases h : ∃ t ∈ T, P t
  · rw [if_pos h]
    obtain ⟨t, ht, hPt⟩ := h
    have hs := single_le_sum (f := fun t => if P t then (1 : ℝ) else 0)
      (fun t _ => by split_ifs <;> norm_num) ht
    simpa only [if_pos hPt] using hs
  · rw [if_neg h]
    exact sum_nonneg fun t _ => by split_ifs <;> norm_num

theorem residueAverage_union_le {α : Type*} (Q : ℕ) (T : Finset α) (P : ℕ → α → Prop) :
    residueAverage Q (fun s => if ∃ t ∈ T, P s t then (1 : ℝ) else 0) ≤
      ∑ t ∈ T, residueAverage Q (fun s => if P s t then (1 : ℝ) else 0) := by
  unfold residueAverage
  calc
    _ ≤ (∑ s ∈ range Q, ∑ t ∈ T, if P s t then (1 : ℝ) else 0) / Q :=
      div_le_div_of_nonneg_right (sum_le_sum fun s _ => finite_union_indicator_le T (P s))
        (Nat.cast_nonneg Q)
    _ = _ := by rw [sum_comm, sum_div]

theorem residueAverage_indicator_dvd_shift {Q d : ℕ} (hQ : 0 < Q)
    (hd : 0 < d) (hdQ : d ∣ Q) (t : ℕ) :
    residueAverage Q (fun s => if d ∣ s + t then (1 : ℝ) else 0) = (d : ℝ)⁻¹ := by
  have hp (n : ℕ) : (if d ∣ n + Q then (1 : ℝ) else 0) = if d ∣ n then 1 else 0 := by
    simp only [← Nat.dvd_add_iff_left hdQ]
  unfold residueAverage
  rw [sum_periodic_block Q (fun n => if d ∣ n then (1 : ℝ) else 0) hp t]
  have hc : (∑ s ∈ range Q, if d ∣ s then (1 : ℝ) else 0) =
      (((range Q).filter (fun s => d ∣ s)).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hc, range_dvd_card_of_dvd hd hdQ, Nat.cast_div hdQ (by exact_mod_cast hd.ne')]
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp

/-- `eq:arith-saturation`: every individual prime-power divisibility event
has its exact reciprocal mass, followed only by the finite union bound. -/
theorem saturation_mass_le {Q : ℕ} (hQ : 0 < Q) (T ps : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (hpQ : ∀ p ∈ ps, p ^ e p ∣ Q) :
    residueAverage Q (fun s =>
      if ∃ t ∈ T, ∃ p ∈ ps, p ^ e p ∣ s + t then (1 : ℝ) else 0) ≤
        (T.card : ℝ) * ∑ p ∈ ps, ((p : ℝ) ^ e p)⁻¹ := by
  have hu (s : ℕ) :
      (if ∃ t ∈ T, ∃ p ∈ ps, p ^ e p ∣ s + t then (1 : ℝ) else 0) ≤
        ∑ t ∈ T, ∑ p ∈ ps, if p ^ e p ∣ s + t then (1 : ℝ) else 0 := by
    by_cases h : ∃ t ∈ T, ∃ p ∈ ps, p ^ e p ∣ s + t
    · rw [if_pos h]
      obtain ⟨t, ht, p, hpmem, hdiv⟩ := h
      have hinner : (1 : ℝ) ≤ ∑ p ∈ ps, if p ^ e p ∣ s + t then (1 : ℝ) else 0 := by
        have hsingle := single_le_sum
          (f := fun p => if p ^ e p ∣ s + t then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hpmem
        simpa only [if_pos hdiv] using hsingle
      exact hinner.trans (single_le_sum
        (f := fun t => ∑ p ∈ ps, if p ^ e p ∣ s + t then (1 : ℝ) else 0)
        (fun t _ => sum_nonneg fun p _ => by split_ifs <;> norm_num) ht)
    · rw [if_neg h]
      exact sum_nonneg fun t _ => sum_nonneg fun p _ => by split_ifs <;> norm_num
  have hmean : residueAverage Q (fun s =>
      if ∃ t ∈ T, ∃ p ∈ ps, p ^ e p ∣ s + t then (1 : ℝ) else 0) ≤
        ∑ t ∈ T, ∑ p ∈ ps, residueAverage Q
          (fun s => if p ^ e p ∣ s + t then (1 : ℝ) else 0) := by
    unfold residueAverage
    calc
      _ ≤ (∑ s ∈ range Q, ∑ t ∈ T, ∑ p ∈ ps,
          if p ^ e p ∣ s + t then (1 : ℝ) else 0) / Q :=
        div_le_div_of_nonneg_right (sum_le_sum fun s _ => hu s) (Nat.cast_nonneg Q)
      _ = _ := by
        rw [sum_comm (s := range Q) (t := T), sum_div]
        apply sum_congr rfl
        intro t ht
        rw [sum_comm (s := range Q) (t := ps), sum_div]
  calc
    _ ≤ ∑ t ∈ T, ∑ p ∈ ps, residueAverage Q
        (fun s => if p ^ e p ∣ s + t then (1 : ℝ) else 0) := hmean
    _ = ∑ _t ∈ T, ∑ p ∈ ps, ((p : ℝ) ^ e p)⁻¹ := by
      apply sum_congr rfl
      intro t ht
      apply sum_congr rfl
      intro p hpmem
      rw [residueAverage_indicator_dvd_shift hQ (pow_pos (hp p hpmem) _) (hpQ p hpmem) t,
        Nat.cast_pow]
    _ = _ := by simp

theorem saturation_mass_le_uniform {Q : ℕ} (hQ : 0 < Q)
    (T ps : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ ps, 0 < p) (hpQ : ∀ p ∈ ps, p ^ e p ∣ Q)
    {δ : ℝ} (hδ : ∀ p ∈ ps, ((p : ℝ) ^ e p)⁻¹ ≤ δ) :
    residueAverage Q (fun s =>
      if ∃ t ∈ T, ∃ p ∈ ps, p ^ e p ∣ s + t then (1 : ℝ) else 0) ≤
        (T.card : ℝ) * ps.card * δ := by
  refine (saturation_mass_le hQ T ps e hp hpQ).trans ?_
  calc
    _ ≤ (T.card : ℝ) * ∑ _p ∈ ps, δ :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => hδ p hp) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem restricted_primeFactors_card_le_OmegaIn (A : Set ℕ) (n : ℕ) :
    (n.primeFactors.filter (fun p => p ∈ A)).card ≤ OmegaIn A n := by
  by_cases hn : n = 0
  · simp [hn, OmegaIn]
  calc
    _ = ∑ _p ∈ n.primeFactors.filter (fun p => p ∈ A), (1 : ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      exact (hpp.dvd_iff_one_le_factorization hn).mp
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)

theorem OmegaIn_univ_eq_cardFactors (n : ℕ) :
    OmegaIn Set.univ n = ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp only [OmegaIn, Set.mem_univ, filter_true, Finsupp.sum, Nat.support_factorization]

theorem sum_shifted_le_prefix (S : Finset ℕ) (t V : ℕ) (f : ℕ → ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n + t ∧ n + t ≤ V) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ S, f (n + t)) ≤ ∑ n ∈ Icc 1 V, f n := by
  have hs : S.image (fun n => n + t) ⊆ Icc 1 V := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr (hS m hm)
  calc
    _ = ∑ n ∈ S.image (fun n => n + t), f n := by
      rw [sum_image]
      intro n hn m hm hnm
      exact Nat.add_right_cancel hnm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hf n)

theorem weighted_shifted_Omega_tail_le (A : Set ℕ) (S T : Finset ℕ)
    (weight : ℕ → ℝ) (V : ℕ) {β z B : ℝ} (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n ∧ weight n ≤ β)
    (hS : ∀ n ∈ S, ∀ t ∈ T, 1 ≤ n + t ∧ n + t ≤ V)
    (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ S, weight n *
      if ∃ t ∈ T, B < (OmegaIn A (n + t) : ℝ) then (1 : ℝ) else 0) ≤
        β * T.card * z ^ (-B) * (V : ℝ) *
          exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
            momentError z) := by
  have hz0 : 0 ≤ z := by linarith
  have hsite (t : ℕ) (ht : t ∈ T) :
      (∑ n ∈ S, weight n * if B < (OmegaIn A (n + t) : ℝ) then (1 : ℝ) else 0) ≤
        β * z ^ (-B) * ((V : ℝ) *
          exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
            momentError z)) := by
    calc
      _ ≤ ∑ n ∈ S, β * (z ^ (-B) * z ^ OmegaIn A (n + t)) := by
        apply sum_le_sum
        intro n hn
        have hm : (if B < (OmegaIn A (n + t) : ℝ) then (1 : ℝ) else 0) ≤
            z ^ (-B) * z ^ OmegaIn A (n + t) := by
          simpa only [mul_one] using
            omega_deletion_le (b := 1) (k := OmegaIn A (n + t)) (B := B) (by norm_num) hz1
        exact mul_le_mul (hw n hn).2 hm (by split_ifs <;> norm_num) hβ
      _ = (β * z ^ (-B)) * ∑ n ∈ S, z ^ OmegaIn A (n + t) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        ring
      _ ≤ (β * z ^ (-B)) * ∑ n ∈ Icc 1 V, z ^ OmegaIn A n :=
        mul_le_mul_of_nonneg_left
          (sum_shifted_le_prefix S t V _ (fun n hn => hS n hn t ht)
            (fun n => pow_nonneg hz0 _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (moment_prefix_nat_le A hz1.le hz2 V) (by positivity)
  calc
    _ ≤ ∑ n ∈ S, weight n * ∑ t ∈ T,
        if B < (OmegaIn A (n + t) : ℝ) then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (finite_union_indicator_le T _) (hw n hn).1
    _ = ∑ t ∈ T, ∑ n ∈ S,
        weight n * if B < (OmegaIn A (n + t) : ℝ) then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _t ∈ T, β * z ^ (-B) * ((V : ℝ) *
        exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
          momentError z)) := sum_le_sum fun t ht => hsite t ht
    _ = _ := by simp; ring

/-- The cap on a count of distinct primes is paid by the same moment;
no conversion of the rest into primes below the middle window occurs. -/
theorem weighted_shifted_distinct_tail_le (A : Set ℕ) (S T : Finset ℕ)
    (weight : ℕ → ℝ) (V : ℕ) {β z B : ℝ} (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n ∧ weight n ≤ β)
    (hS : ∀ n ∈ S, ∀ t ∈ T, 1 ≤ n + t ∧ n + t ≤ V)
    (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ S, weight n *
      if ∃ t ∈ T, B < (((n + t).primeFactors.filter (fun p => p ∈ A)).card : ℝ)
      then (1 : ℝ) else 0) ≤
        β * T.card * z ^ (-B) * (V : ℝ) *
          exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ A), (p : ℝ)⁻¹ +
            momentError z) := by
  refine le_trans ?_ (weighted_shifted_Omega_tail_le A S T weight V hβ hw hS hz1 hz2)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hw n hn).1
  by_cases h : ∃ t ∈ T, B < (((n + t).primeFactors.filter (fun p => p ∈ A)).card : ℝ)
  · obtain ⟨t, ht, hlt⟩ := h
    have hevent : ∃ t ∈ T, B < (OmegaIn A (n + t) : ℝ) := by
      refine ⟨t, ht, hlt.trans_le ?_⟩
      exact_mod_cast restricted_primeFactors_card_le_OmegaIn A (n + t)
    simp only [hevent, if_true]
    split_ifs <;> norm_num
  · simp only [h, if_false]
    split_ifs <;> norm_num

theorem point_mass_le_two_div {N : ℝ} {Q n : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) : pointMass N Q n ≤ 2 / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : 0 < N := by linarith
  refine (point_mass_le hQ hN).trans ?_
  apply div_le_div_of_nonneg_right _ hNr.le
  have hh : 4 * (Q : ℝ) / N ≤ 1 := (div_le_one hNr).mpr hN
  linarith

/-- Rest-cap costs on the literal two-stage sample of Lemma.
-/
theorem sample_distinct_tail_le (A : Set ℕ) {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) (T : Finset ℕ) (hT : ∀ t ∈ T, (t : ℝ) ≤ N)
    {z B : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    (∑ n ∈ sample N, pointMass N Q n *
      if ∃ t ∈ T, B < (((n + t).primeFactors.filter (fun p => p ∈ A)).card : ℝ)
      then (1 : ℝ) else 0) ≤
        6 * T.card * z ^ (-B) *
          exp ((z - 1) * ∑ p ∈ (⌊3 * N⌋₊).primesLE.filter (fun p => p ∈ A),
            (p : ℝ)⁻¹ + momentError z) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : 0 < N := by linarith
  have hs : ∀ n ∈ sample N, ∀ t ∈ T,
      1 ≤ n + t ∧ n + t ≤ ⌊3 * N⌋₊ := by
    intro n hn t ht
    have hn' := mem_Ioc.mp hn
    refine ⟨by omega, ?_⟩
    apply (Nat.le_floor_iff (by linarith : 0 ≤ 3 * N)).mpr
    have hnu : (n : ℝ) ≤ 2 * N :=
      (by exact_mod_cast hn'.2 : (n : ℝ) ≤ ⌊2 * N⌋₊).trans (Nat.floor_le (by linarith))
    push_cast
    linarith [hT t ht]
  have hh := weighted_shifted_distinct_tail_le A (sample N) T (pointMass N Q)
    ⌊3 * N⌋₊ (β := 2 / N) (B := B) (by positivity)
    (fun n _ => ⟨point_mass_nonneg N Q n, point_mass_le_two_div hQ hN⟩) hs hz1 hz2
  refine hh.trans ?_
  have hfloor : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by linarith)
  have hcoef : (2 / N) * (⌊3 * N⌋₊ : ℝ) ≤ 6 := by
    have hm := mul_le_mul_of_nonneg_left hfloor (by positivity : 0 ≤ 2 / N)
    have heq : (2 / N) * (3 * N) = 6 := by field_simp; norm_num
    exact hm.trans_eq heq
  have hm := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ (T.card : ℝ) * z ^ (-B) *
      exp ((z - 1) * ∑ p ∈ (⌊3 * N⌋₊).primesLE.filter (fun p => p ∈ A),
        (p : ℝ)⁻¹ + momentError z) by positivity)
  nlinarith

private theorem inverse_square_step {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  calc
    _ ≤ 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos hn0 hn1)
      push_cast
      nlinarith
    _ = _ := by field_simp; push_cast; ring

private theorem inverse_square_tail_range_le {P : ℕ} (hP : 0 < P) (K : ℕ) :
    (∑ k ∈ range K, (1 : ℝ) / ((P + k + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (P : ℝ) - 1 / ((P + K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [sum_range_succ]
      have hs := inverse_square_step (show 0 < P + K by omega)
      have hh := add_le_add ih hs
      simp only [Nat.add_assoc] at hh ⊢
      linarith

/-- A finite inverse-square tail, sufficient for all large-square events. -/
theorem inverse_square_tail_le {P : ℕ} (hP : 0 < P) (V : ℕ) :
    (∑ p ∈ Ioc P V, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (P : ℝ) := by
  have hs : Ioc P V = Ico (P + 1) (V + 1) := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hs, sum_Ico_eq_sum_range]
  have hh := inverse_square_tail_range_le hP (V - P)
  have hnonneg : (0 : ℝ) ≤ 1 / ((P + (V - P) : ℕ) : ℝ) := by positivity
  have hle : (∑ k ∈ range (V - P), (1 : ℝ) / ((P + k + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (P : ℝ) := by linarith
  simpa only [Nat.add_sub_add_right, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hle

theorem prefix_divisibility_indicator_le (V : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Icc 1 V, if d ∣ n then (1 : ℝ) else 0) ≤ (V : ℝ) / d := by
  rw [← sum_filter, sum_Icc_filter_dvd (fun _ => (1 : ℝ)) V hd]
  simpa using (Nat.cast_div_le (m := V) (n := d) : ((V / d : ℕ) : ℝ) ≤ (V : ℝ) / d)

/-- Large prime squares on any finite sample with a proved atom bound.
Counting multiples in the positive prefix gives the slightly sharper
bound `β |T| V/P`; the paper's additional `N^(-1/2)` term is unnecessary
for this finite estimate. -/
theorem weighted_large_squares_le (S T : Finset ℕ) (weight : ℕ → ℝ)
    (V : ℕ) {P : ℕ} (hP : 0 < P) {β : ℝ} (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n ∧ weight n ≤ β)
    (hS : ∀ n ∈ S, ∀ t ∈ T, 1 ≤ n + t ∧ n + t ≤ V) :
    (∑ n ∈ S, weight n *
      if ∃ t ∈ T, ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n + t then (1 : ℝ) else 0) ≤
        β * T.card * (V : ℝ) / P := by
  have hu (n : ℕ) (hn : n ∈ S) :
      (if ∃ t ∈ T, ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n + t then (1 : ℝ) else 0) ≤
        ∑ t ∈ T, ∑ p ∈ Ioc P V, if p ^ 2 ∣ n + t then (1 : ℝ) else 0 := by
    by_cases h : ∃ t ∈ T, ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n + t
    · rw [if_pos h]
      obtain ⟨t, ht, p, hp, hPp, hpdiv⟩ := h
      have hpV : p ≤ V := (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p).trans
        ((Nat.le_of_dvd (hS n hn t ht).1 hpdiv).trans (hS n hn t ht).2)
      have hmem : p ∈ Ioc P V := mem_Ioc.mpr ⟨hPp, hpV⟩
      have hi : (1 : ℝ) ≤ ∑ p ∈ Ioc P V, if p ^ 2 ∣ n + t then (1 : ℝ) else 0 := by
        have hsingle := single_le_sum
          (f := fun p => if p ^ 2 ∣ n + t then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem
        simpa only [if_pos hpdiv] using hsingle
      exact hi.trans (single_le_sum
        (f := fun t => ∑ p ∈ Ioc P V, if p ^ 2 ∣ n + t then (1 : ℝ) else 0)
        (fun t _ => sum_nonneg fun p _ => by split_ifs <;> norm_num) ht)
    · rw [if_neg h]
      exact sum_nonneg fun t _ => sum_nonneg fun p _ => by split_ifs <;> norm_num
  have hcount (t : ℕ) (ht : t ∈ T) (p : ℕ) (hp : p ∈ Ioc P V) :
      (∑ n ∈ S, if p ^ 2 ∣ n + t then (1 : ℝ) else 0) ≤
        (V : ℝ) / (p : ℝ) ^ 2 := by
    have hp0 : 0 < p := lt_trans hP (mem_Ioc.mp hp).1
    refine (sum_shifted_le_prefix S t V (fun n => if p ^ 2 ∣ n then (1 : ℝ) else 0)
      (fun n hn => hS n hn t ht) (fun n => by split_ifs <;> norm_num)).trans ?_
    simpa only [Nat.cast_pow] using prefix_divisibility_indicator_le V (pow_pos hp0 2)
  calc
    _ ≤ ∑ n ∈ S, β * (∑ t ∈ T, ∑ p ∈ Ioc P V,
        if p ^ 2 ∣ n + t then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul (hw n hn).2 (hu n hn) (by split_ifs <;> norm_num) hβ
    _ = β * ∑ t ∈ T, ∑ p ∈ Ioc P V, ∑ n ∈ S,
        if p ^ 2 ∣ n + t then (1 : ℝ) else 0 := by
      rw [← mul_sum, sum_comm (s := S) (t := T)]
      congr 1
      apply sum_congr rfl
      intro t ht
      rw [sum_comm (s := S) (t := Ioc P V)]
    _ ≤ β * ∑ _t ∈ T, ∑ p ∈ Ioc P V, (V : ℝ) / (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun t ht => sum_le_sum fun p hp => hcount t ht p hp) hβ
    _ = (β * T.card * (V : ℝ)) * ∑ p ∈ Ioc P V, (1 : ℝ) / (p : ℝ) ^ 2 := by
      simp only [div_eq_mul_inv, one_mul, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ (β * T.card * (V : ℝ)) * (1 / (P : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverse_square_tail_le hP V) (by positivity)
    _ = _ := by ring

/-- `eq:arith-squares` for the actual two-stage sample; this sharper
finite estimate implies the displayed paper bound. -/
theorem sample_large_squares_le {N : ℝ} {Q P : ℕ} (hQ : 0 < Q)
    (hP : 0 < P) (hN : 4 * (Q : ℝ) ≤ N) (T : Finset ℕ)
    (hT : ∀ t ∈ T, (t : ℝ) ≤ N) :
    (∑ n ∈ sample N, pointMass N Q n *
      if ∃ t ∈ T, ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ n + t then (1 : ℝ) else 0) ≤
        6 * T.card / (P : ℝ) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : 0 < N := by linarith
  have hs : ∀ n ∈ sample N, ∀ t ∈ T,
      1 ≤ n + t ∧ n + t ≤ ⌊3 * N⌋₊ := by
    intro n hn t ht
    have hn' := mem_Ioc.mp hn
    refine ⟨by omega, ?_⟩
    apply (Nat.le_floor_iff (by linarith : 0 ≤ 3 * N)).mpr
    have hnu : (n : ℝ) ≤ 2 * N :=
      (by exact_mod_cast hn'.2 : (n : ℝ) ≤ ⌊2 * N⌋₊).trans (Nat.floor_le (by linarith))
    push_cast
    linarith [hT t ht]
  have hh := weighted_large_squares_le (sample N) T (pointMass N Q) ⌊3 * N⌋₊ hP
    (β := 2 / N) (by positivity)
    (fun n _ => ⟨point_mass_nonneg N Q n, point_mass_le_two_div hQ hN⟩) hs
  refine hh.trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg P)
  have hfloor : (⌊3 * N⌋₊ : ℝ) ≤ 3 * N := Nat.floor_le (by linarith)
  have hcoef : (2 / N) * (⌊3 * N⌋₊ : ℝ) ≤ 6 := by
    have hm := mul_le_mul_of_nonneg_left hfloor (by positivity : 0 ≤ 2 / N)
    have heq : (2 / N) * (3 * N) = 6 := by field_simp; norm_num
    exact hm.trans_eq heq
  nlinarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg T.card)]

theorem residueAverage_capped_union_tail_le (A : Set ℕ) {Q D : ℕ} (hQ : 0 < Q)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2)
    (hA : ∀ p, p.Prime → p ∈ A → p ≤ D) (T : Finset ℕ) (B : ℝ) :
    residueAverage Q (fun s => if ∃ t ∈ T,
      B < (OmegaIn A (Nat.gcd Q (s + t)) : ℝ) then (1 : ℝ) else 0) ≤
        (T.card : ℝ) * z ^ (-B) *
          exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) := by
  calc
    _ ≤ ∑ t ∈ T, residueAverage Q (fun s =>
        if B < (OmegaIn A (Nat.gcd Q (s + t)) : ℝ) then (1 : ℝ) else 0) :=
      residueAverage_union_le Q T _
    _ ≤ ∑ _t ∈ T, z ^ (-B) *
        exp ((z - 1) * ∑ p ∈ D.primesLE, (p : ℝ)⁻¹ + momentError z) :=
      sum_le_sum fun t _ => residueAverage_capped_tail_le A hQ hz1 hz2 hA t B
    _ = _ := by simp; ring

theorem OmegaIn_univ_gcd_eq_bounded {Q P n : ℕ}
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P) :
    OmegaIn Set.univ (Nat.gcd Q n) = OmegaIn {p : ℕ | p ≤ P} (Nat.gcd Q n) := by
  have hfilter : (Nat.gcd Q n).primeFactors.filter (fun p : ℕ => p ≤ P) =
      (Nat.gcd Q n).primeFactors := by
    apply filter_eq_self.mpr
    intro p hp
    exact honly p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left Q n))
  simp only [OmegaIn, Set.mem_univ, filter_true, Set.mem_ofPred_eq, hfilter]

namespace PaperParameter

/-- The literal rounded exponent already gives the required saturation
probability at every scale with positive `lambda`. -/
theorem primePowerInverse_exponentQ_le (Y : ℝ) (hlambda : 0 < lambda Y)
    {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) ^ exponentQ Y p)⁻¹ ≤ (lambda Y) ^ (-30 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have hceil : 30 * nu Y ≤ (exponentQ Y p : ℝ) * log p :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil (30 * nu Y / log p))
  have hpow : exp (30 * nu Y) ≤ (p : ℝ) ^ exponentQ Y p := by
    calc
      _ ≤ exp ((exponentQ Y p : ℝ) * log p) := exp_le_exp.mpr hceil
      _ = _ := by rw [exp_nat_mul, exp_log hp0]
  have hrec : ((p : ℝ) ^ exponentQ Y p)⁻¹ ≤ (exp (30 * nu Y))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) hpow
  refine hrec.trans_eq ?_
  rw [← exp_neg, rpow_def_of_pos hlambda]
  congr 1
  unfold nu
  ring

theorem saturation_bound (Y : ℝ) (hlambda : 0 < lambda Y) (T : Finset ℕ) :
    residueAverage (Q Y) (fun s => if ∃ t ∈ T, ∃ p ∈ (P Y).primesLE,
      p ^ exponentQ Y p ∣ s + t then (1 : ℝ) else 0) ≤
        (T.card : ℝ) * P Y * (lambda Y) ^ (-30 : ℝ) := by
  have hp (p : ℕ) (hpmem : p ∈ (P Y).primesLE) : 0 < p :=
    (Nat.mem_primesLE.mp hpmem).2.pos
  have hpQ (p : ℕ) (hpmem : p ∈ (P Y).primesLE) : p ^ exponentQ Y p ∣ Q Y :=
    Finset.dvd_prod_of_mem (fun q => q ^ exponentQ Y q) hpmem
  have hh := saturation_mass_le_uniform (Q_pos Y) T (P Y).primesLE (exponentQ Y)
    hp hpQ (fun p hpmem => primePowerInverse_exponentQ_le Y hlambda
      (Nat.mem_primesLE.mp hpmem).2)
  have hsub : (P Y).primesLE ⊆ Icc 1 (P Y) := by
    intro p hpmem
    exact mem_Icc.mpr ⟨hp p hpmem, (Nat.mem_primesLE.mp hpmem).1⟩
  have hc : ((P Y).primesLE.card : ℝ) ≤ P Y := by
    exact_mod_cast (show (P Y).primesLE.card ≤ P Y by simpa using card_le_card hsub)
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) (by positivity)

end PaperParameter

#print axioms residueAverage_capped_moment_le
#print axioms residueAverage_capped_tail_le
#print axioms residueAverage_weighted_capped_moment_bound
#print axioms residueAverage_deletion_cost_le
#print axioms saturation_mass_le
#print axioms sample_distinct_tail_le
#print axioms weighted_large_squares_le
#print axioms sample_large_squares_le
#print axioms PaperParameter.saturation_bound

end LambertDigits.Arithmetic.Model
