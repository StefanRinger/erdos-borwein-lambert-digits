import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ArithmeticPrimePowerSupport
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ResidueMixture
import Mathlib.Data.Nat.ModEq

/-!
# Actual arithmetic-progression divisibility probabilities

The event is literally q dividing n+offset on the original AP class in
(N,2N]. For compatible residues, the Chinese remainder theorem gives
one class modulo lcm(Q,q), with exact relative density gcd(Q,q)/q.
The boundary error is at most two divided by the actual AP cardinality.
This also covers prime powers sharing small prime factors with Q. For
coprime moduli the density is exactly 1/q. No probabilistic independence
or equidistribution premise is used.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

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

/-- The exact sample event has the literal count/cardinality value. -/
theorem apSample_arithmeticDivisibilityMass_eq_count {N Q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (a offset q : ℕ) :
    (apSample N Q a hQ hN).arithmeticDivisibilityMass (fun n => n+offset) q =
      (((apClass N Q a).filter (fun n => q ∣ n+offset)).card : ℝ)/
        (apClass N Q a).card := by
  rw [Sample.arithmeticDivisibilityMass_eq_indicator, apSample_expectation]
  unfold apMean
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem apSample_arithmeticDivisibilityMass_le {N Q q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (hq : 0 < q) (a offset : ℕ) :
    (apSample N Q a hQ hN).arithmeticDivisibilityMass (fun n => n+offset) q ≤
      (Nat.gcd Q q : ℝ)/q+2/(apClass N Q a).card := by
  rw [apSample_arithmeticDivisibilityMass_eq_count]
  have hc : (0 : ℝ) < (apClass N Q a).card := by
    exact_mod_cast card_pos.mpr (apClass_nonempty hQ hN)
  apply (div_le_iff₀ hc).mpr
  have hh := ap_divisibility_count_upper (N := N) hQ hq a offset
  rw [add_mul, div_mul_cancel₀ _ hc.ne']
  simpa only [mul_comm] using hh

/-- Coprime primes and prime powers have their exact reciprocal density. -/
theorem apSample_arithmeticDivisibilityMass_le_of_coprime {N Q q : ℕ}
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (hq : 0 < q) (hcop : Nat.Coprime Q q)
    (a offset : ℕ) :
    (apSample N Q a hQ hN).arithmeticDivisibilityMass (fun n => n+offset) q ≤
      1/(q : ℝ)+2/(apClass N Q a).card := by
  simpa only [hcop.gcd_eq_one, Nat.cast_one] using
    apSample_arithmeticDivisibilityMass_le hQ hN hq a offset

end
end LambertDigits.Digits.Foundation.EntropyTransfer
