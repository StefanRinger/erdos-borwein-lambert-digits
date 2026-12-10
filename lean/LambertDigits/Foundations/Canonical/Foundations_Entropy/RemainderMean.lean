import LambertDigits.Foundations.Canonical.Foundations_Entropy.ArithmeticElementary
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Finite mean of the literal omitted-prime count

This file proves a finite estimate on the actual arithmetic progression.
No model remainder and no independence premise is introduced. The analytic
Mertens-window estimate required to derive O(nu) is a separate remaining step.
The dyadic source parameter here is a natural number, explicitly.
-/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Foundations.Entropy.Remainder

def apClass (N Q a : ℕ) : Finset ℕ :=
  (Ioc N (2 * N)).filter (fun n => Nat.ModEq Q n a)

noncomputable def apMean (N Q a : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ apClass N Q a, f n) / (apClass N Q a).card

noncomputable def dyadicMean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Ioc N (2 * N), f n) / N

theorem apClass_card_error {N Q a : ℕ} (hQ : 0 < Q) :
    |((apClass N Q a).card : ℝ) - (N : ℝ) / Q| < 1 := by
  let u : ℚ := ((2 * N : ℕ) - (a : ℚ)) / Q
  let v : ℚ := ((N : ℚ) - a) / Q
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hnv : v ≤ u := by
    apply div_le_div_of_nonneg_right _ hQq.le
    push_cast
    linarith [show (0 : ℚ) ≤ N from Nat.cast_nonneg N]
  have hfloor : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hnv
  have hcount : ((apClass N Q a).card : ℤ) = ⌊u⌋ - ⌊v⌋ := by
    have h := Nat.Ioc_filter_modEq_card N (2 * N) hQ a
    change ((apClass N Q a).card : ℤ) = max (⌊u⌋ - ⌊v⌋) 0 at h
    rwa [max_eq_left (sub_nonneg.mpr hfloor)] at h
  have hc : ((apClass N Q a).card : ℚ) = (⌊u⌋ : ℚ) - (⌊v⌋ : ℚ) := by
    exact_mod_cast hcount
  have huv : u - v = (N : ℚ) / Q := by
    dsimp [u, v]
    push_cast
    ring
  have hu0 := Int.floor_le u
  have hu1 := Int.lt_floor_add_one u
  have hv0 := Int.floor_le v
  have hv1 := Int.lt_floor_add_one v
  have hrat : |((apClass N Q a).card : ℚ) - (N : ℚ) / Q| < 1 := by
    rw [hc, ← huv]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcast : ((|((apClass N Q a).card : ℚ) - (N : ℚ) / Q| : ℚ) : ℝ) < (1 : ℚ) :=
    Rat.cast_lt.mpr hrat
  simpa using hcast

theorem apClass_nonempty {N Q a : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N) :
    (apClass N Q a).Nonempty := by
  have h := apClass_card_error (N := N) (a := a) hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : 2 * (Q : ℝ) ≤ N := by exact_mod_cast hN
  have hratio : (2 : ℝ) ≤ (N : ℝ) / Q := (le_div_iff₀ hQr).mpr hNr
  have hc : 0 < ((apClass N Q a).card : ℝ) := by
    have hlo := (abs_lt.mp h).1
    linarith
  exact card_pos.mp (by exact_mod_cast hc)

/-- A natural representative of the negative shift, including shift 0. -/
def negativeShiftResidue (q offset : ℕ) : ℕ := q-offset%q

theorem negativeShiftResidue_add_modEq_zero {q : ℕ} (hq : 0 < q) (offset : ℕ) :
    Nat.ModEq q (negativeShiftResidue q offset+offset) 0 := by
  have hm : offset%q ≤ q := (Nat.mod_lt offset hq).le
  calc
    negativeShiftResidue q offset+offset ≡
        negativeShiftResidue q offset+offset%q [MOD q] :=
      (Nat.mod_modEq offset q).symm.add_left _
    _ = q := Nat.sub_add_cancel hm
    _ ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl

theorem dvd_shift_iff_modEq_negativeShift {q : ℕ} (hq : 0 < q) (offset n : ℕ) :
    q ∣ n+offset ↔ Nat.ModEq q n (negativeShiftResidue q offset) := by
  have hb := negativeShiftResidue_add_modEq_zero hq offset
  constructor
  · intro hn
    exact Nat.ModEq.add_right_cancel' offset
      ((Nat.modEq_zero_iff_dvd.mpr hn).trans hb.symm)
  · intro hn
    exact Nat.modEq_zero_iff_dvd.mp ((hn.add_right offset).trans hb)

/-- Compatibility is precisely divisibility of the shifted AP residue
by the common divisor. -/
theorem shifted_crt_compatible {Q q : ℕ} (hq : 0 < q) (a offset : ℕ)
    (hcompat : Nat.gcd Q q ∣ a+offset) :
    Nat.ModEq (Nat.gcd Q q) a (negativeShiftResidue q offset) := by
  have hb := (negativeShiftResidue_add_modEq_zero hq offset).of_dvd (Nat.gcd_dvd_right Q q)
  exact Nat.ModEq.add_right_cancel' offset
    ((Nat.modEq_zero_iff_dvd.mpr hcompat).trans hb.symm)

theorem apClass_divisibility_eq_crt {N Q q : ℕ} (hq : 0 < q) (a offset : ℕ)
    (hcompat : Nat.gcd Q q ∣ a+offset) :
    (apClass N Q a).filter (fun n => q ∣ n+offset) =
      apClass N (Nat.lcm Q q)
        (Nat.chineseRemainder' (shifted_crt_compatible hq a offset hcompat)).val := by
  let r := Nat.chineseRemainder' (shifted_crt_compatible hq a offset hcompat)
  ext n
  simp only [apClass, mem_filter, and_assoc]
  constructor
  · rintro ⟨hn, hQ, hdiv⟩
    refine ⟨hn, ?_⟩
    exact Nat.mod_lcm (hQ.trans r.property.1.symm)
      (((dvd_shift_iff_modEq_negativeShift hq offset n).mp hdiv).trans r.property.2.symm)
  · rintro ⟨hn, hboth⟩
    exact ⟨hn, (hboth.of_dvd (Nat.dvd_lcm_left Q q)).trans r.property.1,
      (dvd_shift_iff_modEq_negativeShift hq offset n).mpr
        ((hboth.of_dvd (Nat.dvd_lcm_right Q q)).trans r.property.2)⟩

theorem apClass_divisibility_eq_empty_of_incompatible {N Q q : ℕ}
    (a offset : ℕ) (hcompat : ¬Nat.gcd Q q ∣ a+offset) :
    (apClass N Q a).filter (fun n => q ∣ n+offset) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
  have hQ := (mem_filter.mp hn).2
  have hcong := (hQ.of_dvd (Nat.gcd_dvd_left Q q)).add_right offset
  exact hcompat ((hcong.dvd_iff dvd_rfl).mp
    ((Nat.gcd_dvd_right Q q).trans hdiv))

theorem real_ap_crt_density {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q) :
    (Q : ℝ)/(Nat.lcm Q q : ℝ) = (Nat.gcd Q q : ℝ)/q := by
  have hL : 0 < Nat.lcm Q q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hQ.ne' hq.ne')
  have hL0 : (Nat.lcm Q q : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  apply (div_eq_div_iff hL0 hq0).mpr
  exact_mod_cast (Nat.gcd_mul_lcm Q q).symm

/-- Two actual interval boundary errors are retained explicitly. -/
theorem ap_divisibility_count_error_compatible {N Q q : ℕ}
    (hQ : 0 < Q) (hq : 0 < q) (a offset : ℕ)
    (hcompat : Nat.gcd Q q ∣ a+offset) :
    |(((apClass N Q a).filter (fun n => q ∣ n+offset)).card : ℝ) -
      ((apClass N Q a).card : ℝ)*((Nat.gcd Q q : ℝ)/q)| ≤ 2 := by
  have hL : 0 < Nat.lcm Q q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hQ.ne' hq.ne')
  have hcount := (apClass_card_error (N := N)
    (a := (Nat.chineseRemainder' (shifted_crt_compatible hq a offset hcompat)).val) hL).le
  rw [← apClass_divisibility_eq_crt hq a offset hcompat] at hcount
  have hbase := (apClass_card_error (N := N) (a := a) hQ).le
  have hρ0 : (0 : ℝ) ≤ (Nat.gcd Q q : ℝ)/q := by positivity
  have hρ1 : (Nat.gcd Q q : ℝ)/q ≤ 1 := by
    apply (div_le_one (show (0 : ℝ) < q by exact_mod_cast hq)).mpr
    exact_mod_cast Nat.le_of_dvd hq (Nat.gcd_dvd_right Q q)
  have hid : (N : ℝ)/(Nat.lcm Q q : ℝ) =
      ((N : ℝ)/Q)*((Nat.gcd Q q : ℝ)/q) := by
    rw [← real_ap_crt_density hQ hq]
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
  have hlo := mul_le_mul_of_nonneg_right (abs_le.mp hbase).1 hρ0
  have hhi := mul_le_mul_of_nonneg_right (abs_le.mp hbase).2 hρ0
  have hc := abs_le.mp hcount
  apply abs_le.mpr
  constructor <;> nlinarith

theorem ap_divisibility_count_upper {N Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (a offset : ℕ) :
    (((apClass N Q a).filter (fun n => q ∣ n+offset)).card : ℝ) ≤
      ((apClass N Q a).card : ℝ)*((Nat.gcd Q q : ℝ)/q)+2 := by
  by_cases hcompat : Nat.gcd Q q ∣ a+offset
  · have h := (abs_le.mp (ap_divisibility_count_error_compatible (N := N) hQ hq a offset hcompat)).2
    linarith
  · rw [apClass_divisibility_eq_empty_of_incompatible a offset hcompat]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- Two distinct primes larger than sqrt(X) cannot both divide a
positive integer at most X. -/
theorem large_prime_divisors_card_le_one (P : Finset ℕ) {n X : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hn : n ≠ 0) (hX : n ≤ X)
    (hlarge : ∀ p ∈ P, Nat.sqrt X < p) :
    (P.filter fun p => p ∣ n).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
  obtain ⟨hqP, hqn⟩ := mem_filter.mp hq
  by_contra hne
  have hcop := (Nat.coprime_primes (hprime p hpP) (hprime q hqP)).mpr hne
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
  have hlo := Nat.mul_le_mul (Nat.succ_le_iff.mpr (hlarge p hpP))
    (Nat.succ_le_iff.mpr (hlarge q hqP))
  have hroot := Nat.lt_succ_sqrt X
  omega

def divisorCount (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter fun p => p ∣ n).card

theorem sum_divisor_count (A P : Finset ℕ) (offset : ℕ) :
    (∑ n ∈ A, (divisorCount P (n+offset) : ℝ)) =
      ∑ p ∈ P, (((A.filter fun n => p ∣ n+offset).card : ℕ) : ℝ) := by
  simp only [divisorCount, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact sum_comm

theorem ap_mean_divisor_split (N Q a offset : ℕ) (P : Finset ℕ) (cut : ℕ) :
    apMean N Q a (fun n => (divisorCount P (n+offset) : ℝ)) =
      apMean N Q a (fun n => (divisorCount (P.filter fun p => p ≤ cut) (n+offset) : ℝ)) +
      apMean N Q a (fun n => (divisorCount (P.filter fun p => ¬ p ≤ cut) (n+offset) : ℝ)) := by
  simp only [apMean, sum_divisor_count]
  rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ cut)
    (fun p => (((apClass N Q a).filter fun n => p ∣ n+offset).card : ℝ)), add_div]

theorem ap_mean_divisor_reciprocal {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p) :
    apMean N Q a (fun n => (divisorCount P (n+offset) : ℝ)) ≤
      (∑ p ∈ P, 1/(p : ℝ))+2*(P.card : ℝ)/(apClass N Q a).card := by
  have hc : (0 : ℝ) < (apClass N Q a).card := by
    exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  unfold apMean
  rw [sum_divisor_count]
  calc
    _ ≤ (∑ p ∈ P, (((apClass N Q a).card : ℝ)*(1/(p : ℝ))+2))/
        (apClass N Q a).card := by
      apply div_le_div_of_nonneg_right _ hc.le
      apply sum_le_sum
      intro p hp
      simpa only [(hcop p hp).gcd_eq_one, Nat.cast_one] using
        ap_divisibility_count_upper (N := N) hQ (hprime p hp).pos a offset
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      field_simp [hc.ne']
      <;> ring

theorem ap_mean_divisor_large {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X)
    (hlarge : ∀ p ∈ P, Nat.sqrt X < p) :
    apMean N Q a (fun n => (divisorCount P (n+offset) : ℝ)) ≤ 1 := by
  have hc : (0 : ℝ) < (apClass N Q a).card := by
    exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _n ∈ apClass N Q a, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hn0 : n+offset ≠ 0 := by
        have hi := mem_Ioc.mp (mem_filter.mp hn).1
        omega
      exact_mod_cast large_prime_divisors_card_le_one P hprime hn0 (hX n hn) hlarge
    _ = _ := by simp

/-- Only primes at most sqrt(X) incur an interval boundary error.
The remaining actual prime divisors cost at most one pointwise. -/
theorem ap_mean_divisor_sharp {N Q : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    apMean N Q a (fun n => (divisorCount P (n+offset) : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt X), 1/(p : ℝ))+
      2*(Nat.sqrt X : ℝ)/(apClass N Q a).card+1 := by
  let V := P.filter fun p => p ≤ Nat.sqrt X
  let T := P.filter fun p => ¬ p ≤ Nat.sqrt X
  have hcard : (V.card : ℝ) ≤ Nat.sqrt X := by
    have hsub : V ⊆ Ioc 0 (Nat.sqrt X) := by
      intro p hp
      exact mem_Ioc.mpr ⟨(hprime p (mem_filter.mp hp).1).pos, (mem_filter.mp hp).2⟩
    have hcardNat : V.card ≤ Nat.sqrt X := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
    exact_mod_cast hcardNat
  have hs := ap_mean_divisor_reciprocal hQ hN a offset V
    (fun p hp => hprime p (mem_filter.mp hp).1)
    (fun p hp => hcop p (mem_filter.mp hp).1)
  have hb := ap_mean_divisor_large hQ hN a offset X T
    (fun p hp => hprime p (mem_filter.mp hp).1) hX
    (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have he : 2*(V.card : ℝ)/(apClass N Q a).card ≤
      2*(Nat.sqrt X : ℝ)/(apClass N Q a).card :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)
  rw [ap_mean_divisor_split N Q a offset P (Nat.sqrt X)]
  exact add_le_add (hs.trans (add_le_add le_rfl he)) hb

def outsideTo (D : ℕ) (inside : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun p => p.Prime ∧ D < p ∧ p ∉ inside

theorem remainder_count_eq_divisor_count {D n X : ℕ} (inside : Finset ℕ)
    (hn : 0 < n) (hX : n ≤ X) :
    LambertDigits.Foundations.Entropy.remainderCount D inside n = divisorCount (outsideTo D inside X) n := by
  unfold LambertDigits.Foundations.Entropy.remainderCount divisorCount outsideTo
  congr 1
  ext p
  simp only [mem_filter, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hpn, _⟩, hpD, hpI⟩
    exact ⟨⟨by have hh := Nat.le_of_dvd hn hpn; omega, hp, hpD, hpI⟩, hpn⟩
  · rintro ⟨⟨_, hp, hpD, hpI⟩, hpn⟩
    exact ⟨⟨hp, hpn, hn.ne'⟩, hpD, hpI⟩

/-- The literal V_t of the omega example on the original AP source.
This finite theorem leaves the later Mertens-window evaluation explicit. -/
theorem remainder_mean_finite {N Q D : ℕ} (hQ : 0 < Q) (hN : 2*Q ≤ N)
    (a offset X : ℕ) (inside : Finset ℕ)
    (hcop : ∀ p : ℕ, p.Prime → D < p → p ∉ inside → p ≤ X → Nat.Coprime Q p)
    (hX : ∀ n ∈ apClass N Q a, n+offset ≤ X) :
    apMean N Q a (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (n+offset) : ℝ)) ≤
      (∑ p ∈ (outsideTo D inside X).filter (fun p => p ≤ Nat.sqrt X), 1/(p : ℝ))+
      2*(Nat.sqrt X : ℝ)/(apClass N Q a).card+1 := by
  have he : apMean N Q a (fun n => (LambertDigits.Foundations.Entropy.remainderCount D inside (n+offset) : ℝ)) =
      apMean N Q a (fun n => (divisorCount (outsideTo D inside X) (n+offset) : ℝ)) := by
    unfold apMean
    congr 1
    apply sum_congr rfl
    intro n hn
    have hi := mem_Ioc.mp (mem_filter.mp hn).1
    exact congrArg (fun k : ℕ => (k : ℝ))
      (remainder_count_eq_divisor_count (D := D) inside (by omega) (hX n hn))
  rw [he]
  apply ap_mean_divisor_sharp hQ hN a offset X _ _ _ hX
  · intro p hp
    exact (mem_filter.mp hp).2.1
  · intro p hp
    obtain ⟨hpX, hprime, hpD, hpI⟩ := mem_filter.mp hp
    exact hcop p hprime hpD hpI (by have hh := mem_range.mp hpX; omega)

#print axioms ap_divisibility_count_upper
#print axioms ap_mean_divisor_sharp
#print axioms remainder_mean_finite

end LambertDigits.Foundations.Entropy.Remainder
