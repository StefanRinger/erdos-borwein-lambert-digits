import LambertDigits.Pairs.FixedGap.TauEvents

/-! # Exact binary extraction in rational divisor ratios -/

noncomputable section
open Filter Finset
open scoped Classical Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: cor:single-gap (Corollary 4.7), extraction of an exact
nonnegative binary shift from a rational relation with odd numerator and denominator. -/
theorem binaryNaturalRatio {A B a a' : ℕ} (hA : A ≠ 0) (hB : B ≠ 0)
    (ha : Odd a) (ha' : Odd a') (k : ℕ) :
    a'*B=2^k*a*A ↔
      a'*(ordCompl[2] B)=a*(ordCompl[2] A) ∧ B.factorization 2=A.factorization 2+k := by
  have ha0 : a ≠ 0 := by intro h; exact Nat.not_odd_zero (h ▸ ha)
  have ha'0 : a' ≠ 0 := by intro h; exact Nat.not_odd_zero (h ▸ ha')
  have ha2 : ¬2 ∣ a := by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr ha
  have ha'2 : ¬2 ∣ a' := by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr ha'
  have hfa : a.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd ha2
  have hfa' : a'.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd ha'2
  have hca : ordCompl[2] a=a :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd a Nat.prime_two).mpr (Or.inr ha2)
  have hca' : ordCompl[2] a'=a' :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd a' Nat.prime_two).mpr (Or.inr ha'2)
  have hp0 : 2^k ≠ (0 : ℕ) := by positivity
  constructor
  · intro h
    constructor
    · have hunit := congrArg (fun z : ℕ => ordCompl[2] z) h
      simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two,
        hca, hca', one_mul] using hunit
    · have hexp := congrArg (fun z : ℕ => z.factorization 2) h
      simp only [Nat.factorization_mul ha'0 hB,
        Nat.factorization_mul (mul_ne_zero hp0 ha0) hA,
        Nat.factorization_mul hp0 ha0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.prime_two.factorization_self, hfa, hfa', zero_add, add_zero, mul_one] at hexp
      omega
  · rintro ⟨hunit, hexp⟩
    have hda := Nat.ordProj_mul_ordCompl_eq_self A 2
    have hdb := Nat.ordProj_mul_ordCompl_eq_self B 2
    change 2^A.factorization 2*(ordCompl[2] A)=A at hda
    change 2^B.factorization 2*(ordCompl[2] B)=B at hdb
    calc
      a'*B = a'*(2^B.factorization 2*(ordCompl[2] B)) := by rw [hdb]
      _ = 2^k*2^A.factorization 2*(a'*(ordCompl[2] B)) := by rw [hexp, pow_add]; ring
      _ = 2^k*2^A.factorization 2*(a*(ordCompl[2] A)) := by rw [hunit]
      _ = 2^k*a*(2^A.factorization 2*(ordCompl[2] A)) := by ring
      _ = 2^k*a*A := by rw [hda]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.binaryNaturalRatio
