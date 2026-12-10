import LambertDigits.Divisors.ComparisonPatterns

/-! # Centers and periodic factors of the finite comparison

The center identities and unchanged twist class in the first comparison
of `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- Changing the p-coordinate removes exactly one factor of p at the center. -/
theorem changedResidues_center_primePower
    {m p v : ℕ} (hm : 0 < m) (hp : p.Prime) (hv : 1 ≤ v)
    (hmv : m.factorization p = v) {ℓ : ℕ} (hℓ : ℓ.Prime) (e : ℕ) :
    patternDivides (changedResidues m p v) (ℓ ^ e) 0 ↔ ℓ ^ e ∣ m / p := by
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hmp : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  rw [changedResidues_primePower_divides_iff m p v hℓ e 0]
  by_cases hℓp : ℓ = p
  · subst ℓ
    have hnot : ¬ p ∣ m + 1 := by
      intro hD
      have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hpm).mpr hD
      have := Nat.le_of_dvd (by decide : 0 < 1) h1
      have := hp.two_le
      omega
    have hfac : (m / p).factorization p = v - 1 := by
      simp only [Nat.factorization_div hpm, Finsupp.tsub_apply,
        hp.factorization, Finsupp.single_eq_same, hmv]
    have hnumpos : 0 < m + (m + 1) * centerShift p v := by omega
    have hdiv : p ^ e ∣ m + (m + 1) * centerShift p v ↔ p ^ e ∣ m / p := by
      rw [hp.pow_dvd_iff_le_factorization hnumpos.ne',
        hp.pow_dvd_iff_le_factorization hmp.ne',
        changed_center_factorization hp hv hm hmv, hfac]
    simpa only [if_pos rfl, if_true, localDenominator, if_neg hnot, zero_add,
      ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Int.natCast_dvd_natCast] using hdiv
  · have hfac : (m / p).factorization ℓ = m.factorization ℓ := by
      simp [Nat.factorization_div hpm, hp.factorization, hℓp, Ne.symm hℓp]
    have hdiv : ℓ ^ e ∣ m ↔ ℓ ^ e ∣ m / p := by
      rw [hℓ.pow_dvd_iff_le_factorization hm.ne',
        hℓ.pow_dvd_iff_le_factorization hmp.ne', hfac]
    simpa only [if_neg hℓp, add_zero, mul_zero,
      ← Nat.cast_pow, Int.natCast_dvd_natCast] using hdiv

/-- The changed center has precisely the positive divisors of m/p. -/
theorem changedResidues_center_divides_iff
    {m p v : ℕ} (hm : 0 < m) (hp : p.Prime) (hv : 1 ≤ v)
    (hmv : m.factorization p = v) (a : ℕ) :
    patternDivides (changedResidues m p v) a 0 ↔ 0 < a ∧ a ∣ m / p := by
  by_cases ha : 0 < a
  · rw [and_iff_right ha, patternDivides_iff_prime_powers
      (changedResidues m p v) (changedResidues_compatible m p v) ha 0]
    constructor
    · intro h
      apply (Nat.dvd_iff_prime_pow_dvd_dvd (m / p) a).mpr
      intro ℓ e hℓ hℓe
      exact (changedResidues_center_primePower hm hp hv hmv hℓ e).mp (h ℓ e hℓ hℓe)
    · intro h ℓ e hℓ hℓe
      exact (changedResidues_center_primePower hm hp hv hmv hℓ e).mpr (hℓe.trans h)
  · simp only [patternDivides, ha, false_and]

/-- A modulus not containing the distinguished prime sees no change. -/
theorem primeCoordinateShift_eq_zero_of_not_dvd
    (p v Q : ℕ) [NeZero Q] (hpQ : ¬ p ∣ Q) :
    primeCoordinateShift p v Q = 0 := by
  apply eq_of_primePower_castHom_eq
  intro ℓ
  have hne : (ℓ : ℕ) ≠ p := by
    intro he
    exact hpQ (he ▸ Nat.dvd_of_mem_primeFactors ℓ.property)
  rw [primeCoordinateShift_full_component, if_neg hne, map_zero]

/-- The two comparison points have the same residue modulo every modulus
coprime to the distinguished prime. -/
theorem changedResidues_eq_base_of_not_dvd
    (m p v Q : ℕ) [NeZero Q] (hpQ : ¬ p ∣ Q) :
    changedResidues m p v Q = baseResidues m Q := by
  rw [changedResidues, primeCoordinateShift_eq_zero_of_not_dvd p v Q hpQ, add_zero]

/-- The rational comparison center is a unit whenever the integer center is. -/
theorem baseResidues_isUnit
    (m d : ℕ) [NeZero d] (hmd : Nat.Coprime m d) : IsUnit (baseResidues m d) := by
  have hgm : Nat.gcd (baseResidues m d).val d ∣ m := by
    simpa only [Int.cast_zero, add_zero] using
      gcd_val_dvd_of_pattern_divisors (baseResidues m) (baseResidues_compatible m) 0 m
        (fun a ha => (baseResidues_center_divides_iff m a).mp ha |>.2) d
  have hg1 : Nat.gcd (baseResidues m d).val d ∣ 1 := by
    rw [← hmd.gcd_eq_one]
    exact Nat.dvd_gcd hgm (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime (baseResidues m d).val d := Nat.dvd_one.mp hg1
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_iff_coprime (baseResidues m d).val d).mpr hcop

/-- The ordinary center sums differ by exactly the top p-slice. -/
theorem center_divisor_sums_sub_eq_slice
    (c : ℕ → ℤ) {m p v : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hv : 1 ≤ v) (hmv : m.factorization p = v) :
    (∑ a ∈ m.divisors, c a) - (∑ a ∈ (m / p).divisors, c a) =
      LambertDigits.Thin.sliceSum c p v m := by
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hmp : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  apply LambertDigits.Thin.sum_divisors_sub_eq_slice_of_support_dvd_iff hm.ne' hmp.ne'
  intro a hca
  by_cases ha : a = 0
  · simp only [ha, zero_dvd_iff, hm.ne', hmp.ne', false_and]
  · apply LambertDigits.Thin.small_dvd_iff_after_valuation_drop ha (le_refl a) hm.ne' hmp.ne' hv hmv
    · simp only [Nat.factorization_div hpm, Finsupp.tsub_apply,
        hp.factorization, Finsupp.single_eq_same, hmv]
    · intro ℓ hℓ hℓa hℓp
      simp [Nat.factorization_div hpm, hp.factorization, hℓp, Ne.symm hℓp]

#print axioms changedResidues_center_primePower
#print axioms changedResidues_center_divides_iff
#print axioms primeCoordinateShift_eq_zero_of_not_dvd
#print axioms changedResidues_eq_base_of_not_dvd
#print axioms baseResidues_isUnit
#print axioms center_divisor_sums_sub_eq_slice

end LambertDigits.Divisors
