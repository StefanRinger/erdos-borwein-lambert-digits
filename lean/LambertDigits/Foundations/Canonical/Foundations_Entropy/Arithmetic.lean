import LambertDigits.Foundations.Canonical.Foundations_Entropy.ArithmeticElementary
import LambertDigits.Foundations.Entropy.FrameworkData

namespace LambertDigits.Foundations.Entropy

/-- The paper modulus contains d*p for every row d and every small prime p. -/
theorem dilation_mul_prime_dvd_framework_modulus {D d p : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hp : p.Prime) (hpD : p ≤ D) :
    d * p ∣ frameworkModulus D := by
  apply mul_dvd_mul
  · exact LambertDigits.Arithmetic.Model.dvd_divisor_modulus (Finset.mem_Icc.mpr ⟨hd, hdD⟩)
  · exact Finset.dvd_prod_of_mem (fun q : ℕ => q)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

/-- Lemma2.2(a): the small-prime correction is fixed on a paper residue class. -/
theorem small_count_constant_framework_modulus {D d m m' : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hm : 0 < m) (hm' : 0 < m')
    (hmod : Nat.ModEq (frameworkModulus D) (d * m) (d * m')) :
    smallCount D m = smallCount D m' :=
  small_count_constant hd hm hm'
    (fun p hp hpD => dilation_mul_prime_dvd_framework_modulus hd hdD hp hpD) hmod

/-- All small primes divide the cofactor progression modulus L*/d. -/
theorem prime_dvd_framework_quotient {D d p : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hp : p.Prime) (hpD : p ≤ D) :
    p ∣ frameworkModulus D / d := by
  obtain ⟨k, hk⟩ := dilation_mul_prime_dvd_framework_modulus hd hdD hp hpD
  refine ⟨k, ?_⟩
  rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hd]

/-- Lemma unshared, including roughness and vanishing gamma everywhere in a row. -/
theorem unpartitioned_and_gamma_zero {D d x m : ℕ}
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (hx : isRough D x)
    (hmod : Nat.ModEq (frameworkModulus D / d) m x) :
    LambertDigits.Digits.Foundation.Pivot.IsUnshared D d x ∧ isRough D m ∧ smallCount D m = 0 := by
  obtain ⟨hdlo, hdhi⟩ := hd
  have hdpos : 0 < d := by omega
  have hrough : isRough D m := rough_of_mod_eq
    (fun p hp hpD => prime_dvd_framework_quotient hdpos hdhi hp hpD) hmod hx
  exact ⟨unpartitioned_of_rough ⟨hdlo, hdhi⟩ hx, hrough,
    small_count_eq_zero_of_rough hrough⟩

/-- Dividing a true source progression by a fixed divisor gives the actual
cofactor progression; this is an identity on source integers, not a model law. -/
theorem cofactor_progression {d Q n s t m x : ℕ}
    (hd : 0 < d) (hdQ : d ∣ Q) (hns : Nat.ModEq Q n s)
    (hn : n+t = d*m) (hs : s+t = d*x) : Nat.ModEq (Q/d) m x := by
  have hh : Nat.ModEq Q (d*m) (d*x) := by
    rw [← hn, ← hs]
    exact hns.add_right t
  apply Nat.ModEq.mul_left_cancel' hd.ne'
  simpa only [Nat.mul_div_cancel' hdQ] using hh

/-- The unshared lemma for an actual source n in the original residue class.
The offset identities include every chosen row and every allowed position. -/
theorem unpartitioned_at_actual_source {D d n s t m x : ℕ}
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d) (hx : isRough D x)
    (hns : Nat.ModEq (frameworkModulus D) n s)
    (hn : n+t = d*m) (hs : s+t = d*x) :
    LambertDigits.Digits.Foundation.Pivot.IsUnshared D d x ∧ isRough D m ∧ smallCount D m = 0 := by
  have hdpos : 0 < d := by obtain ⟨h, _⟩ := hd; omega
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (Finset.mem_Icc.mpr ⟨hdpos,hd.2⟩)) _
  exact unpartitioned_and_gamma_zero hd hx (cofactor_progression hdpos hdQ hns hn hs)

#print axioms cofactor_progression
#print axioms unpartitioned_at_actual_source

#print axioms dilation_mul_prime_dvd_framework_modulus
#print axioms small_count_constant_framework_modulus
#print axioms unpartitioned_and_gamma_zero

end LambertDigits.Foundations.Entropy
