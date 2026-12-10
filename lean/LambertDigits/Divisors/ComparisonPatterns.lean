import LambertDigits.Divisors.ComparisonResidues
import LambertDigits.Thin.DisksPatterns

/-! # Divisor patterns for the first comparison

The two finite compatible families reproduce the center and the strict
prime-power window in `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- Pattern divisibility can be tested on all prime-power divisors. -/
theorem patternDivides_iff_prime_powers
    (r : PositiveResidues) (hr : CompatiblePositiveResidues r)
    {a : ℕ} (ha : 0 < a) (h : ℤ) :
    patternDivides r a h ↔
      ∀ p e : ℕ, p.Prime → p ^ e ∣ a → patternDivides r (p ^ e) h := by
  letI : NeZero a := ⟨ha.ne'⟩
  rw [patternDivides_iff_dvd_val r hr ha (dvd_refl a) h]
  constructor
  · intro hdiv p e hp hpe
    exact (patternDivides_iff_dvd_val r hr (pow_pos hp.pos _) hpe h).mpr
      (hpe.trans hdiv)
  · intro hdiv
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).mpr
    intro p e hp hpe
    exact (patternDivides_iff_dvd_val r hr (pow_pos hp.pos _) hpe h).mp
      (hdiv p e hp hpe)

/-- Prime-power divisibility of the rational pattern is divisibility
of its integer numerator by the same prime power. -/
theorem baseResidues_primePower_divides_iff
    (m : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (e : ℕ) (h : ℤ) :
    patternDivides (baseResidues m) (ℓ ^ e) h ↔
      (ℓ : ℤ) ^ e ∣ (m : ℤ) + (localDenominator m ℓ : ℤ) * h := by
  letI : NeZero (ℓ ^ e) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have heq : (localDenominator m ℓ : ZMod (ℓ ^ e)) * baseResidues m (ℓ ^ e) = m := by
    simpa only [ZMod.castHom_self, RingHom.id_apply] using
      baseResidues_local_equation m hℓ (dvd_refl (ℓ ^ e))
  have hu : IsUnit (localDenominator m ℓ : ZMod (ℓ ^ e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (localDenominator_coprime_pow m hℓ e)
  have hz : ((((m : ℤ) + (localDenominator m ℓ : ℤ) * h) : ℤ) : ZMod (ℓ ^ e)) = 0 ↔
      (ℓ : ℤ) ^ e ∣ (m : ℤ) + (localDenominator m ℓ : ℤ) * h := by
    simpa only [Nat.cast_pow] using ZMod.intCast_zmod_eq_zero_iff_dvd
      ((m : ℤ) + (localDenominator m ℓ : ℤ) * h) (ℓ ^ e)
  rw [patternDivides, and_iff_right (pow_pos hℓ.pos e), ← hz]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← heq, ← mul_add]
  exact hu.mul_right_eq_zero.symm

/-- At a pure prime-power modulus the coordinate change is explicit. -/
theorem primeCoordinateShift_primePower
    (p v : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (e : ℕ) :
    primeCoordinateShift p v (ℓ ^ e) =
      if ℓ = p then (centerShift p v : ZMod (ℓ ^ e)) else 0 := by
  letI : NeZero (ℓ ^ e) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  simpa only [ZMod.castHom_self, RingHom.id_apply] using
    primeCoordinateShift_local p v hℓ (dvd_refl (ℓ ^ e))

/-- Prime powers at the changed prime read the shifted numerator;
all other prime powers retain the original one. -/
theorem changedResidues_primePower_divides_iff
    (m p v : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (e : ℕ) (h : ℤ) :
    patternDivides (changedResidues m p v) (ℓ ^ e) h ↔
      (ℓ : ℤ) ^ e ∣ (m : ℤ) + (localDenominator m ℓ : ℤ) *
        (h + if ℓ = p then (centerShift p v : ℤ) else 0) := by
  have he : patternDivides (changedResidues m p v) (ℓ ^ e) h ↔
      patternDivides (baseResidues m) (ℓ ^ e)
        (h + if ℓ = p then (centerShift p v : ℤ) else 0) := by
    unfold patternDivides changedResidues
    rw [primeCoordinateShift_primePower p v hℓ e]
    by_cases hℓp : ℓ = p
    · simp only [if_pos hℓp, Int.cast_add, Int.cast_natCast, add_assoc, add_comm, add_left_comm]
    · simp only [if_neg hℓp, add_zero, Int.cast_zero]
  exact he.trans (baseResidues_primePower_divides_iff m hℓ e _)

/-- The first comparison center has exactly the positive divisors of m. -/
theorem baseResidues_center_divides_iff (m a : ℕ) :
    patternDivides (baseResidues m) a 0 ↔ 0 < a ∧ a ∣ m := by
  by_cases ha : 0 < a
  · rw [and_iff_right ha, patternDivides_iff_prime_powers
      (baseResidues m) (baseResidues_compatible m) ha 0]
    constructor
    · intro h
      apply (Nat.dvd_iff_prime_pow_dvd_dvd m a).mpr
      intro p e hp hpe
      have hh := (baseResidues_primePower_divides_iff m hp e 0).mp (h p e hp hpe)
      simpa only [mul_zero, add_zero, ← Nat.cast_pow, Int.natCast_dvd_natCast] using hh
    · intro h p e hp hpe
      apply (baseResidues_primePower_divides_iff m hp e 0).mpr
      simpa only [mul_zero, add_zero, ← Nat.cast_pow, Int.natCast_dvd_natCast] using hpe.trans h
  · simp only [patternDivides, ha, false_and]

/-- The two comparison patterns have identical divisor indicators
throughout the strict punctured prime-power window. -/
theorem comparison_patterns_agree_offcenter
    {m p v : ℕ} (hm : 0 < m) (hp : p.Prime) (hv : 1 ≤ v)
    (hmv : m.factorization p = v)
    (h : ℤ) (hh : h ≠ 0) (hwindow : 3 * h.natAbs < p ^ v) (a : ℕ) :
    patternDivides (baseResidues m) a h ↔
      patternDivides (changedResidues m p v) a h := by
  by_cases ha : 0 < a
  · rw [patternDivides_iff_prime_powers (baseResidues m) (baseResidues_compatible m) ha h,
      patternDivides_iff_prime_powers (changedResidues m p v)
        (changedResidues_compatible m p v) ha h]
    apply forall_congr'
    intro ℓ
    apply forall_congr'
    intro e
    apply imp_congr_right
    intro hℓ
    apply imp_congr_right
    intro hℓe
    rw [baseResidues_primePower_divides_iff m hℓ e h,
      changedResidues_primePower_divides_iff m p v hℓ e h]
    by_cases hℓp : ℓ = p
    · subst ℓ
      have hpm : p ∣ m := by
        apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
        omega
      have hnot : ¬ p ∣ m + 1 := by
        intro hD
        have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hpm).mpr hD
        have := Nat.le_of_dvd (by decide : 0 < 1) h1
        have := hp.two_le
        omega
      simp only [if_pos rfl, localDenominator, if_neg hnot]
      exact offcenter_numerator_power_divisibility hp hv
        ((hp.pow_dvd_iff_le_factorization hm.ne').mpr hmv.ge) h hh hwindow e
    · simp only [if_neg hℓp, add_zero]
  · simp only [patternDivides, ha, false_and]

#print axioms patternDivides_iff_prime_powers
#print axioms baseResidues_primePower_divides_iff
#print axioms primeCoordinateShift_primePower
#print axioms changedResidues_primePower_divides_iff
#print axioms baseResidues_center_divides_iff
#print axioms comparison_patterns_agree_offcenter

end LambertDigits.Divisors
