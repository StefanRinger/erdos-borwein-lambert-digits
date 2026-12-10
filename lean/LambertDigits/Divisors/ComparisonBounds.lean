import LambertDigits.Divisors.ComparisonPatterns

/-! # Polynomial divisor bounds for the comparison patterns

The common positive divisor bound used in the fixed-pattern transition
of `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- The common integer divisor bound for both shifted comparison patterns. -/
def comparisonDivisor (m t : ℕ) (h : ℤ) : ℕ :=
  Int.natAbs
    (((m : ℤ) + (m + 1) * h) *
     ((m : ℤ) + (2 * m + 1) * h) *
     ((m : ℤ) + (m + 1) * (h + t)))

/-- A larger positive denominator prevents any integer zero of the numerator. -/
theorem linearNumerator_ne_zero {m D : ℕ} (hm : 0 < m) (hmD : m < D) (h : ℤ) :
    (m : ℤ) + D * h ≠ 0 := by
  intro hz
  have hd : (D : ℤ) ∣ (m : ℤ) := by
    refine ⟨-h, ?_⟩
    nlinarith only [hz]
  have hdn : D ∣ m := Int.natCast_dvd_natCast.mp hd
  exact hmD.not_ge (Nat.le_of_dvd hm hdn)

/-- The common bound is positive at every positive or negative integer shift. -/
theorem comparisonDivisor_pos {m : ℕ} (hm : 0 < m) (t : ℕ) (h : ℤ) :
    0 < comparisonDivisor m t h := by
  have hA : (m : ℤ) + (m + 1) * h ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      linearNumerator_ne_zero (D := m + 1) hm (by omega) h
  have hB : (m : ℤ) + (2 * m + 1) * h ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      linearNumerator_ne_zero (D := 2 * m + 1) hm (by omega) h
  have hC : (m : ℤ) + (m + 1) * (h + t) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      linearNumerator_ne_zero (D := m + 1) hm (by omega) (h + t)
  apply Int.natAbs_pos.mpr
  exact mul_ne_zero (mul_ne_zero hA hB) hC

/-- The absolute numerator has its elementary linear bound. -/
theorem linearNumerator_natAbs_le (m D : ℕ) (h : ℤ) :
    ((m : ℤ) + D * h).natAbs ≤ m + D * h.natAbs := by
  simpa only [Int.natAbs_natCast, Int.natAbs_mul] using
    Int.natAbs_add_le (m : ℤ) ((D : ℤ) * h)

/-- A fixed sixth-degree bound is uniform in the integer shift and the center. -/
theorem comparisonDivisor_le {m t : ℕ} (ht : t ≤ m) (h : ℤ) :
    comparisonDivisor m t h ≤ 8 * (2 + m + h.natAbs) ^ 6 := by
  let N := 2 + m + h.natAbs
  have hA : ((m : ℤ) + (m + 1) * h).natAbs ≤ N ^ 2 := by
    calc
      _ ≤ m + (m + 1) * h.natAbs := linearNumerator_natAbs_le m (m + 1) h
      _ ≤ (m + 1) * (h.natAbs + 1) := by nlinarith
      _ ≤ N * N := Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
      _ = N ^ 2 := by ring
  have hB : ((m : ℤ) + (2 * m + 1) * h).natAbs ≤ 2 * N ^ 2 := by
    calc
      _ ≤ m + (2 * m + 1) * h.natAbs := linearNumerator_natAbs_le m (2 * m + 1) h
      _ ≤ 2 * ((m + 1) * (h.natAbs + 1)) := by
        have he : 2 * ((m + 1) * (h.natAbs + 1)) =
            (m + (2 * m + 1) * h.natAbs) + (m + h.natAbs + 2) := by ring
        rw [he]
        omega
      _ ≤ 2 * (N * N) := Nat.mul_le_mul_left 2
        (Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega))
      _ = 2 * N ^ 2 := by ring
  have hshift : (h + (t : ℤ)).natAbs ≤ h.natAbs + t := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_add_le h (t : ℤ)
  have hC : ((m : ℤ) + (m + 1) * (h + t)).natAbs ≤ N ^ 2 := by
    calc
      _ ≤ m + (m + 1) * (h + t).natAbs := linearNumerator_natAbs_le m (m + 1) (h + t)
      _ ≤ m + (m + 1) * (h.natAbs + t) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (m + 1) hshift) m
      _ ≤ (m + 1) * (h.natAbs + t + 1) := by nlinarith
      _ ≤ N * N := Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
      _ = N ^ 2 := by ring
  unfold comparisonDivisor
  rw [Int.natAbs_mul, Int.natAbs_mul]
  calc
    _ ≤ N ^ 2 * (2 * N ^ 2) * N ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC
    _ = 2 * N ^ 6 := by ring
    _ ≤ 8 * N ^ 6 := Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)

/-- Divisibility of any one numerator implies divisibility of their product. -/
theorem primePower_dvd_comparisonDivisor_of_factor
    (m t ℓ e : ℕ) (h : ℤ)
    (hd : (ℓ : ℤ) ^ e ∣ (m : ℤ) + (m + 1) * h ∨
      (ℓ : ℤ) ^ e ∣ (m : ℤ) + (2 * m + 1) * h ∨
      (ℓ : ℤ) ^ e ∣ (m : ℤ) + (m + 1) * (h + t)) :
    ℓ ^ e ∣ comparisonDivisor m t h := by
  unfold comparisonDivisor
  apply Int.natCast_dvd.mp
  have hprod : (ℓ : ℤ) ^ e ∣
      ((m : ℤ) + (m + 1) * h) * ((m : ℤ) + (2 * m + 1) * h) *
        ((m : ℤ) + (m + 1) * (h + t)) := by
    rcases hd with hA | hB | hC
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB _) _
    · exact dvd_mul_of_dvd_right hC _
  simpa only [Nat.cast_pow] using hprod

/-- Every divisor of the first pattern divides the common polynomial bound. -/
theorem base_pattern_divisor_bound (m t : ℕ) (h : ℤ) (a : ℕ)
    (ha : patternDivides (baseResidues m) a h) : a ∣ comparisonDivisor m t h := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).mpr
  intro ℓ e hℓ hℓa
  have hloc := (patternDivides_iff_prime_powers (baseResidues m)
    (baseResidues_compatible m) ha.1 h).mp ha ℓ e hℓ hℓa
  have hnum := (baseResidues_primePower_divides_iff m hℓ e h).mp hloc
  apply primePower_dvd_comparisonDivisor_of_factor m t ℓ e h
  by_cases hD : ℓ ∣ m + 1
  · right; left
    simpa only [localDenominator, if_pos hD, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] using hnum
  · left
    simpa only [localDenominator, if_neg hD, Nat.cast_add, Nat.cast_one] using hnum

/-- Every divisor of the changed pattern obeys the same polynomial bound. -/
theorem changed_pattern_divisor_bound
    (m p v : ℕ) (hp : p.Prime) (hpm : p ∣ m) (h : ℤ) (a : ℕ)
    (ha : patternDivides (changedResidues m p v) a h) :
    a ∣ comparisonDivisor m (centerShift p v) h := by
  have hnot : ¬ p ∣ m + 1 := by
    intro hD
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hpm).mpr hD
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hp.two_le
    omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ a).mpr
  intro ℓ e hℓ hℓa
  have hloc := (patternDivides_iff_prime_powers (changedResidues m p v)
    (changedResidues_compatible m p v) ha.1 h).mp ha ℓ e hℓ hℓa
  have hnum := (changedResidues_primePower_divides_iff m p v hℓ e h).mp hloc
  apply primePower_dvd_comparisonDivisor_of_factor m (centerShift p v) ℓ e h
  by_cases hℓp : ℓ = p
  · subst ℓ
    right; right
    simpa only [if_pos rfl, if_true, localDenominator, if_neg hnot,
      Nat.cast_add, Nat.cast_one] using hnum
  · by_cases hD : ℓ ∣ m + 1
    · right; left
      simpa only [if_neg hℓp, add_zero, localDenominator, if_pos hD,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hnum
    · left
      simpa only [if_neg hℓp, add_zero, localDenominator, if_neg hD,
        Nat.cast_add, Nat.cast_one] using hnum

/-- The two comparison points have a common positive polynomial divisor bound.
-/
theorem comparison_pattern_divisor_bound
    {m p v : ℕ} (hm : 0 < m) (hp : p.Prime) (hv : 1 ≤ v)
    (hmv : m.factorization p = v) (h : ℤ) :
    0 < comparisonDivisor m (centerShift p v) h ∧
      comparisonDivisor m (centerShift p v) h ≤ 8 * (2 + m + h.natAbs) ^ 6 ∧
      ∀ a : ℕ,
        (patternDivides (baseResidues m) a h ∨
          patternDivides (changedResidues m p v) a h) →
        a ∣ comparisonDivisor m (centerShift p v) h := by
  have hpv : p ^ v ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne').mpr hmv.ge
  have hpm : p ∣ m := (dvd_pow_self p (by omega : v ≠ 0)).trans hpv
  refine ⟨comparisonDivisor_pos hm _ h,
    comparisonDivisor_le ((centerShift_pos_lt hp hv).2.le.trans (Nat.le_of_dvd hm hpv)) h, ?_⟩
  intro a ha
  rcases ha with ha | ha
  · exact base_pattern_divisor_bound m _ h a ha
  · exact changed_pattern_divisor_bound m p v hp hpm h a ha

#print axioms linearNumerator_ne_zero
#print axioms comparisonDivisor_pos
#print axioms linearNumerator_natAbs_le
#print axioms comparisonDivisor_le
#print axioms primePower_dvd_comparisonDivisor_of_factor
#print axioms base_pattern_divisor_bound
#print axioms changed_pattern_divisor_bound
#print axioms comparison_pattern_divisor_bound

end LambertDigits.Divisors
