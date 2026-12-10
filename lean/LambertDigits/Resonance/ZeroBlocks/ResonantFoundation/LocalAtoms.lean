import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.BernoulliCore
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ArithmeticSieve

/-!
# Literal product-truncated Bernoulli atoms and exact-core intensities

The product cutoff is part of the finite family itself. The lower bound loses
only the actual Bernoulli product-tail mass and the explicitly proved
prime-square discrepancy. Atom estimates and Rankin estimates can therefore
be supplied in their original analytic form, without assuming the later
hit-intensity bounds.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def primeProduct (d : Finset ℕ) : ℕ := ∏ p ∈ d, p

noncomputable def truncatedCardFamily (P : Finset ℕ) (k : ℕ) (D : ℝ) :
    Finset (Finset ℕ) :=
  P.powerset.filter (fun d => d.card = k ∧ (primeProduct d : ℝ) ≤ D)

noncomputable def cardProductTail (P : Finset ℕ) (k : ℕ) (D : ℝ) : ℝ :=
  ∑ d ∈ P.powerset with d.card = k ∧ D < (primeProduct d : ℝ), bernoulliWeight P d

theorem mem_truncatedCardFamily {P d : Finset ℕ} {k : ℕ} {D : ℝ} :
    d ∈ truncatedCardFamily P k D ↔
      d ⊆ P ∧ d.card = k ∧ (primeProduct d : ℝ) ≤ D := by
  simp only [truncatedCardFamily, mem_filter, mem_powerset]

theorem cardProductTail_nonneg (P : Finset ℕ) (k : ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) : 0 ≤ cardProductTail P k D :=
  sum_nonneg fun _d _hd => bernoulliWeight_nonneg hP

theorem bernoulliAtom_eq_truncated_add_tail (P : Finset ℕ) (k : ℕ) (D : ℝ) :
    bernoulliAtom P k =
      (∑ d ∈ truncatedCardFamily P k D, bernoulliWeight P d) + cardProductTail P k D := by
  unfold bernoulliAtom truncatedCardFamily cardProductTail
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases hc : d.card = k
  · by_cases hD : (primeProduct d : ℝ) ≤ D
    · simp [hc, hD, not_lt.mpr hD]
    · simp [hc, hD, lt_of_not_ge hD]
  · simp [hc]

theorem truncatedCardFamily_gap_le (P : Finset ℕ) (k : ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    (∑ d ∈ truncatedCardFamily P k D, (bernoulliWeight P d - coreWeight P d)) ≤
      ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2 := by
  calc
    _ ≤ ∑ d ∈ P.powerset, (bernoulliWeight P d - coreWeight P d) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro d hd hnot
        exact sub_nonneg.mpr (coreWeight_le_bernoulliWeight hP (mem_powerset.mp hd)))
    _ ≤ _ := bernoulli_core_total_gap_le P hP

theorem truncatedCardFamily_mass_nonneg (P : Finset ℕ) (k : ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    0 ≤ ∑ d ∈ truncatedCardFamily P k D, coreWeight P d :=
  sum_nonneg fun _d _hd => coreWeight_nonneg hP

/-- Exact point-atom comparison, including the real product cutoff. -/
theorem truncatedCardFamily_mass_bounds (P : Finset ℕ) (k : ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    bernoulliAtom P k - (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) - cardProductTail P k D ≤
      (∑ d ∈ truncatedCardFamily P k D, coreWeight P d) ∧
    (∑ d ∈ truncatedCardFamily P k D, coreWeight P d) ≤ bernoulliAtom P k := by
  have hs := bernoulliAtom_eq_truncated_add_tail P k D
  have hg := truncatedCardFamily_gap_le P k D hP
  rw [sum_sub_distrib] at hg
  have hn := cardProductTail_nonneg P k D hP
  have hu : (∑ d ∈ truncatedCardFamily P k D, coreWeight P d) ≤
      ∑ d ∈ truncatedCardFamily P k D, bernoulliWeight P d := by
    apply sum_le_sum
    intro d hd
    exact coreWeight_le_bernoulliWeight hP (mem_truncatedCardFamily.mp hd).1
  constructor <;> linarith

/-- A local central-limit bound and a literal Rankin tail estimate imply
the truncated intensity bounds. Neither conclusion is an input. -/
theorem truncatedCardFamily_bounds_of_atom_tail (P : Finset ℕ) (k : ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) {lower upper tail : ℝ}
    (hlo : lower ≤ bernoulliAtom P k) (hhi : bernoulliAtom P k ≤ upper)
    (htail : cardProductTail P k D ≤ tail) :
    lower - (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) - tail ≤
      (∑ d ∈ truncatedCardFamily P k D, coreWeight P d) ∧
    (∑ d ∈ truncatedCardFamily P k D, coreWeight P d) ≤ upper := by
  have h := truncatedCardFamily_mass_bounds P k D hP
  constructor <;> linarith [h.1, h.2]

namespace ArithmeticSieveData

/-- Each genuine arithmetic hit family is an explicitly truncated cardinality
family. The pointwise Bernoulli and product-tail hypotheses are retained. -/
theorem intensity_bounds_of_atom_tail (S : ArithmeticSieveData)
    (k : ℕ → ℕ) (D lower upper tail : ℕ → ℝ)
    (hfamily : ∀ j ∈ S.shifts, S.family j = truncatedCardFamily S.primes (k j) (D j))
    (hlo : ∀ j ∈ S.shifts, lower j ≤ bernoulliAtom S.primes (k j))
    (hhi : ∀ j ∈ S.shifts, bernoulliAtom S.primes (k j) ≤ upper j)
    (htail : ∀ j ∈ S.shifts, cardProductTail S.primes (k j) (D j) ≤ tail j) :
    ∀ j ∈ S.shifts,
      lower j - (∑ p ∈ S.primes, (p : ℝ)⁻¹ ^ 2) - tail j ≤ S.intensity j ∧
      S.intensity j ≤ upper j := by
  intro j hj
  unfold intensity
  rw [hfamily j hj]
  exact truncatedCardFamily_bounds_of_atom_tail S.primes (k j) (D j)
    (fun p hp => (S.prime_mem p hp).one_lt.le) (hlo j hj) (hhi j hj) (htail j hj)

theorem totalIntensity_bounds_of_atom_tail (S : ArithmeticSieveData)
    (k : ℕ → ℕ) (D lower upper tail : ℕ → ℝ)
    (hfamily : ∀ j ∈ S.shifts, S.family j = truncatedCardFamily S.primes (k j) (D j))
    (hlo : ∀ j ∈ S.shifts, lower j ≤ bernoulliAtom S.primes (k j))
    (hhi : ∀ j ∈ S.shifts, bernoulliAtom S.primes (k j) ≤ upper j)
    (htail : ∀ j ∈ S.shifts, cardProductTail S.primes (k j) (D j) ≤ tail j) :
    (∑ j ∈ S.shifts, lower j) - (S.shifts.card : ℝ) *
        (∑ p ∈ S.primes, (p : ℝ)⁻¹ ^ 2) - (∑ j ∈ S.shifts, tail j) ≤
      S.totalIntensity ∧
    S.totalIntensity ≤ ∑ j ∈ S.shifts, upper j := by
  have h := S.intensity_bounds_of_atom_tail k D lower upper tail hfamily hlo hhi htail
  constructor
  · have hs := sum_le_sum (fun j hj => (h j hj).1)
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, totalIntensity] using hs
  · exact sum_le_sum fun j hj => (h j hj).2

end ArithmeticSieveData
end LambertDigits.Digits.Foundation.Resonant
