import LambertDigits.Divisors.ComparisonCenters
import LambertDigits.Divisors.ComparisonBounds
import LambertDigits.Divisors.PatternFilterLimit

/-! # Exact coefficients of the first comparison

These are the center and punctured-window identities used in the proof
of  `thm:pisot-large-divisors`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- A pattern with precisely the divisors of a positive integer has the
ordinary divisor sum, independently of its supplied common divisor bound. -/
theorem patternDivisorSum_eq_sum_of_exact_divisors
    (c : ℕ → ℤ) (r : PositiveResidues) {D n : ℕ}
    (hD : 0 < D) (hn : 0 < n) (h : ℤ)
    (hpat : ∀ a, patternDivides r a h ↔ 0 < a ∧ a ∣ n)
    (hdiv : ∀ a, patternDivides r a h → a ∣ D) :
    patternDivisorSum c r D h = ∑ a ∈ n.divisors, c a := by
  unfold patternDivisorSum
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨_, ha⟩
    exact ⟨(hpat a).mp ha |>.2, hn.ne'⟩
  · rintro ⟨han, _⟩
    have ha := (hpat a).mpr ⟨Nat.pos_of_dvd_of_pos han hn, han⟩
    exact ⟨⟨hdiv a ha, hD.ne'⟩, ha⟩

/-- The first comparison center has the ordinary divisor coefficient at m. -/
theorem base_comparison_center
    (c : ℕ → ℤ) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    patternDivisorSum c (baseResidues m) (comparisonDivisor m t 0) 0 =
      ∑ a ∈ m.divisors, c a := by
  exact patternDivisorSum_eq_sum_of_exact_divisors c (baseResidues m)
    (comparisonDivisor_pos hm t 0) hm 0
    (baseResidues_center_divides_iff m)
    (base_pattern_divisor_bound m t 0)

/-- The changed comparison center has the ordinary divisor coefficient at m/p. -/
theorem changed_comparison_center
    (c : ℕ → ℤ) {m p v : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hv : 1 ≤ v) (hmv : m.factorization p = v) :
    patternDivisorSum c (changedResidues m p v)
      (comparisonDivisor m (centerShift p v) 0) 0 =
      ∑ a ∈ (m / p).divisors, c a := by
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hmp : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
  exact patternDivisorSum_eq_sum_of_exact_divisors c (changedResidues m p v)
    (comparisonDivisor_pos hm _ 0) hmp 0
    (changedResidues_center_divides_iff hm hp hv hmv)
    (changed_pattern_divisor_bound m p v hp hpm 0)

/-- All off-center divisor coefficients in the common window agree exactly. -/
theorem comparison_divisor_coefficients_agree
    (c : ℕ → ℤ) {m p v : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hv : 1 ≤ v) (hmv : m.factorization p = v)
    (h : ℤ) (hh : h ≠ 0) (hwindow : 3 * h.natAbs < p ^ v) :
    patternDivisorSum c (baseResidues m) (comparisonDivisor m (centerShift p v) h) h =
      patternDivisorSum c (changedResidues m p v)
        (comparisonDivisor m (centerShift p v) h) h := by
  unfold patternDivisorSum
  apply sum_congr rfl
  intro a ha
  simp only [comparison_patterns_agree_offcenter hm hp hv hmv h hh hwindow a]

/-- The periodic multipliers and complete coefficients agree in the same window. -/
theorem comparison_coefficients_agree
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {d m p v : ℕ} [NeZero d]
    (hm : 0 < m) (hmd : Nat.Coprime m d) (hp : p.Prime)
    (hv : 1 ≤ v) (hmv : m.factorization p = v)
    (h : ℤ) (hh : h ≠ 0) (hwindow : 3 * h.natAbs < p ^ v) :
    patternCoefficient c (baseResidues m) (comparisonDivisor m (centerShift p v)) χ d h =
      patternCoefficient c (changedResidues m p v)
        (comparisonDivisor m (centerShift p v)) χ d h := by
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    have h1 : p ∣ 1 := hmd.gcd_eq_one ▸ Nat.dvd_gcd hpm hpd
    exact hp.not_dvd_one h1
  unfold patternCoefficient
  rw [changedResidues_eq_base_of_not_dvd m p v d hpd,
    comparison_divisor_coefficients_agree c hm hp hv hmv h hh hwindow]

/-- The exact center difference is the periodic unit value times the top slice. -/
theorem comparison_coefficients_center_sub
    (c : ℕ → ℤ) (χ : ℤ → ℤ) {d m p v : ℕ} [NeZero d]
    (hm : 0 < m) (hmd : Nat.Coprime m d) (hp : p.Prime)
    (hv : 1 ≤ v) (hmv : m.factorization p = v) :
    patternCoefficient c (baseResidues m) (comparisonDivisor m (centerShift p v)) χ d 0 -
      patternCoefficient c (changedResidues m p v)
        (comparisonDivisor m (centerShift p v)) χ d 0 =
      χ (baseResidues m d).val * LambertDigits.Thin.sliceSum c p v m := by
  have hpm : p ∣ m := by
    apply (hp.dvd_iff_one_le_factorization hm.ne').mpr
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    have h1 : p ∣ 1 := hmd.gcd_eq_one ▸ Nat.dvd_gcd hpm hpd
    exact hp.not_dvd_one h1
  unfold patternCoefficient
  rw [changedResidues_eq_base_of_not_dvd m p v d hpd,
    base_comparison_center c hm, changed_comparison_center c hm hp hv hmv,
    add_zero, ← mul_sub, center_divisor_sums_sub_eq_slice c hm hp hv hmv]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.patternDivisorSum_eq_sum_of_exact_divisors
#print axioms LambertDigits.Divisors.base_comparison_center
#print axioms LambertDigits.Divisors.changed_comparison_center
#print axioms LambertDigits.Divisors.comparison_divisor_coefficients_agree
#print axioms LambertDigits.Divisors.comparison_coefficients_agree
#print axioms LambertDigits.Divisors.comparison_coefficients_center_sub
