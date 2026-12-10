import LambertDigits.Foundations.Analytic.RealAPPrimeMeans
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.APDivisibility
import LambertDigits.Pisot.Transfer.MultiplicativeArithmeticSigned

/-! arbitrary positive divisor moduli on the
literal real source. Only finite CRT counting is adapted; N is unchanged.
Adapted from `APDivisibility` and the signed multiplicative arithmetic module.
-/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Pisot.Transfer
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:Frest (Lemma F.3), the exact arbitrary-modulus CRT event on the original real source. -/
theorem realAPDivisibilityClassEqCRT {N : ℝ} {Q q : ℕ} (hq : 0 < q) (a offset : ℕ)
    (hcompat : Nat.gcd Q q ∣ a+offset) :
    (initialClass N Q a).filter (fun n : ℕ => q ∣ n+offset) =
      initialClass N (Nat.lcm Q q)
        (Nat.chineseRemainder' (shifted_crt_compatible hq a offset hcompat)).val := by
  let r := Nat.chineseRemainder' (shifted_crt_compatible hq a offset hcompat)
  ext n
  simp only [initialClass, mem_filter, and_assoc]
  constructor
  · rintro ⟨hn, hQ, hdiv⟩
    refine ⟨hn, ?_⟩
    exact Nat.mod_lcm (hQ.trans r.property.1.symm)
      (((dvd_shift_iff_modEq_negativeShift hq offset n).mp hdiv).trans r.property.2.symm)
  · rintro ⟨hn, hboth⟩
    exact ⟨hn, (hboth.of_dvd (Nat.dvd_lcm_left Q q)).trans r.property.1,
      (dvd_shift_iff_modEq_negativeShift hq offset n).mpr
        ((hboth.of_dvd (Nat.dvd_lcm_right Q q)).trans r.property.2)⟩

/-- Paper: lem:Frest (Lemma F.3), the exact arbitrary-modulus CRT event on the original real source. -/
theorem realAPDivisibilityClassEmpty {N : ℝ} {Q q : ℕ}
    (a offset : ℕ) (hcompat : ¬Nat.gcd Q q ∣ a+offset) :
    (initialClass N Q a).filter (fun n : ℕ => q ∣ n+offset) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
  have hQ := (mem_filter.mp hn).2
  have hcong := (hQ.of_dvd (Nat.gcd_dvd_left Q q)).add_right offset
  exact hcompat ((hcong.dvd_iff dvd_rfl).mp
    ((Nat.gcd_dvd_right Q q).trans hdiv))

/-- Paper: lem:Frest (Lemma F.3), the two true interval boundary errors are retained. -/
theorem realAPDivisibilityCountErrorCompatible {N : ℝ} {Q q : ℕ}
    (hN : 0 ≤ N) (hQ : 0 < Q) (hq : 0 < q) (a offset : ℕ)
    (hcompat : Nat.gcd Q q ∣ a+offset) :
    |(((initialClass N Q a).filter (fun n : ℕ => q ∣ n+offset)).card : ℝ) -
      ((initialClass N Q a).card : ℝ)*((Nat.gcd Q q : ℝ)/q)| ≤ 2 := by
  have hL : 0 < Nat.lcm Q q := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hQ.ne' hq.ne')
  have hcount := (initial_class_card_error_sharp N (Nat.lcm Q q)
    (Nat.chineseRemainder' (shifted_crt_compatible hq a offset hcompat)).val hN hL).le
  rw [← realAPDivisibilityClassEqCRT hq a offset hcompat] at hcount
  have hbase := (initial_class_card_error_sharp N Q a hN hQ).le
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

/-- Paper: lem:Frest (Lemma F.3), no compatibility assumption is needed for the true event upper bound. -/
theorem realAPDivisibilityCountUpper {N : ℝ} {Q q : ℕ} (hN : 0 ≤ N) (hQ : 0 < Q) (hq : 0 < q)
    (a offset : ℕ) :
    (((initialClass N Q a).filter (fun n : ℕ => q ∣ n+offset)).card : ℝ) ≤
      ((initialClass N Q a).card : ℝ)*((Nat.gcd Q q : ℝ)/q)+2 := by
  by_cases hcompat : Nat.gcd Q q ∣ a+offset
  · have h := (abs_le.mp (realAPDivisibilityCountErrorCompatible hN hQ hq a offset hcompat)).2
    linarith
  · rw [realAPDivisibilityClassEmpty a offset hcompat]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- Paper: lem:Frest (Lemma F.3), the real sample event is normalized by its actual cardinality. -/
theorem realAPDivisibilityMassEqCount {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) (offset q : ℕ) :
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass (fun n => n+offset) q =
      (((probe N Q s).filter (fun n : ℕ => q ∣ n+offset)).card : ℝ) /
        (probe N Q s).card := by
  rw [Sample.arithmeticDivisibilityMass_eq_indicator, realAPSampleExpectation]
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Paper: lem:Frest (Lemma F.3), arbitrary prime powers may share small factors with Q. -/
theorem realAPDivisibilityMassLe {N : ℝ} {Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hq : 0 < q)
    (s : Fin Q) (offset : ℕ) :
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass (fun n => n+offset) q ≤
      (Nat.gcd Q q : ℝ) / q + 2 / (probe N Q s).card := by
  rw [realAPDivisibilityMassEqCount]
  have hc : (0 : ℝ) < (probe N Q s).card := by
    exact_mod_cast card_pos.mpr (LambertDigits.Arithmetic.Model.initial_class_nonempty hQ hN)
  apply (div_le_iff₀ hc).mpr
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  have hh := realAPDivisibilityCountUpper hN0 hQ hq s.val offset
  rw [add_mul, div_mul_cancel₀ _ hc.ne']
  simpa only [probe, mul_comm] using hh

/-- Paper: lem:Frest (Lemma F.3), a signed argument is reduced only modulo q, with no change of source. -/
theorem realAPSignedDivisibilityMassEq {N : ℝ} {Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hq : 0 < q)
    (s : Fin Q) (t : ℤ) (hnt : ∀ n ∈ probe N Q s, 0 ≤ (n : ℤ) + t) :
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) q =
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => n + signedRemainderRepresentative q t) q := by
  rw [Sample.arithmeticDivisibilityMass_eq_indicator,
    Sample.arithmeticDivisibilityMass_eq_indicator]
  unfold Sample.expectation
  apply sum_congr rfl
  intro n hn
  simp only [signed_arithmetic_value_dvd_iff hq t (hnt n hn)]

/-- Paper: lem:Frest (Lemma F.3), literal signed arbitrary-modulus divisibility on a real AP. -/
theorem realAPSignedDivisibilityMassLe {N : ℝ} {Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hq : 0 < q)
    (s : Fin Q) (t : ℤ) (hnt : ∀ n ∈ probe N Q s, 0 ≤ (n : ℤ) + t) :
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) q ≤
      (Nat.gcd Q q : ℝ) / q + 2 / (probe N Q s).card := by
  rw [realAPSignedDivisibilityMassEq hQ hN hq s t hnt]
  exact realAPDivisibilityMassLe hQ hN hq _ _

/-- Paper: lem:Frest (Lemma F.3), the coprime case retains the exact reciprocal density. -/
theorem realAPSignedDivisibilityMassLeCoprime {N : ℝ} {Q q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hq : 0 < q)
    (hcop : Nat.Coprime Q q) (s : Fin Q) (t : ℤ)
    (hnt : ∀ n ∈ probe N Q s, 0 ≤ (n : ℤ) + t) :
    (realAPSample N Q s hQ hN).arithmeticDivisibilityMass
      (fun n => signedArithmeticValue n t) q ≤
      1 / (q : ℝ) + 2 / (probe N Q s).card := by
  simpa only [hcop.gcd_eq_one, Nat.cast_one] using
    realAPSignedDivisibilityMassLe hQ hN hq s t hnt

/-- Paper: lem:Frest (Lemma F.3), the true normalization error is bounded on every real scale N≥2Q. -/
theorem realAPInvCardLe {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (s : Fin Q) :
    1 / ((probe N Q s).card : ℝ) ≤ 2 * (Q : ℝ) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNr : 0 < N := by linarith
  have hcard := (abs_lt.mp (sample_card_error_sharp N Q s hNr.le hQ)).1
  have hratio : 2 ≤ N / (Q : ℝ) := (le_div_iff₀ hQr).mpr hN
  have hc : (0 : ℝ) < (probe N Q s).card := by linarith
  apply (div_le_div_iff₀ hc hNr).mpr
  have hh : N / (Q : ℝ) ≤ 2 * (probe N Q s).card := by linarith
  have hm := (div_le_iff₀ hQr).mp hh
  nlinarith

end LambertDigits.Foundations.Analytic
