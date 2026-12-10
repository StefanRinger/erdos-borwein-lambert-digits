import LambertDigits.Arithmetic.Model.ModelProgressionNormalization
import Mathlib.Data.Nat.ModEq

/-!
# Divisibility exceptions inside the actual progression

The count retains both real endpoints and the original normalization W/u.
Compatible congruences give one class modulo the least common multiple.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- Paper: lem:sg-progressions (Lemma C.2), the actual shifted
divisibility exception inside the chosen progression. -/
def divisibilityProgression (u : ℝ) (W s d h : ℕ) : Finset ℕ :=
  (initialClass u W s).filter (fun n => d ∣ n + h)

/-- Paper: lem:sg-progressions (Lemma C.2), compatible shifted
divisibility exceptions lie in a single class modulo lcm(W,d). -/
theorem divisibilityProgressionSubset {u : ℝ} {W s d h a : ℕ}
    (ha : a ∈ divisibilityProgression u W s d h) :
    divisibilityProgression u W s d h ⊆ initialClass u (Nat.lcm W d) a := by
  intro n hn
  obtain ⟨haClass, haDiv⟩ := mem_filter.mp ha
  obtain ⟨hnClass, hnDiv⟩ := mem_filter.mp hn
  obtain ⟨haSource, haMod⟩ := mem_filter.mp haClass
  obtain ⟨hnSource, hnMod⟩ := mem_filter.mp hnClass
  have hdivMod : Nat.ModEq d (n + h) (a + h) :=
    (Nat.modEq_zero_iff_dvd.mpr hnDiv).trans (Nat.modEq_zero_iff_dvd.mpr haDiv).symm
  exact mem_filter.mpr ⟨hnSource,
    Nat.mod_lcm (hnMod.trans haMod.symm) (Nat.ModEq.add_right_cancel' h hdivMod)⟩

/-- Paper: lem:sg-progressions (Lemma C.2), a uniform lcm count
with the exact real interval and an explicit single rounding unit. -/
theorem divisibilityProgressionCard (u : ℝ) (hu : 0 ≤ u)
    {W d : ℕ} (hW : 0 < W) (hd : 0 < d) (s h : ℕ) :
    ((divisibilityProgression u W s d h).card : ℝ) ≤
      u / (Nat.lcm W d : ℝ) + 1 := by
  by_cases hn : (divisibilityProgression u W s d h).Nonempty
  · obtain ⟨a, ha⟩ := hn
    have hc : ((divisibilityProgression u W s d h).card : ℝ) ≤
        (initialClass u (Nat.lcm W d) a).card := by
      exact_mod_cast card_le_card (divisibilityProgressionSubset ha)
    have he := (abs_lt.mp (initial_class_card_error_sharp u
      (Nat.lcm W d) a hu (Nat.lcm_pos hW hd))).2
    linarith
  · have he : divisibilityProgression u W s d h = ∅ :=
      not_nonempty_iff_eq_empty.mp hn
    rw [he, card_empty, Nat.cast_zero]
    positivity

/-- Paper: lem:sg-progressions (Lemma C.2), the normalized
divisibility mass keeps the rounding error W/u. -/
theorem divisibilityProgressionMass (u : ℝ) (hu : 0 < u)
    {W d : ℕ} (hW : 0 < W) (hd : 0 < d) (s h : ℕ) :
    (W : ℝ) / u * ((divisibilityProgression u W s d h).card : ℝ) ≤
      (W : ℝ) / (Nat.lcm W d : ℝ) + (W : ℝ) / u := by
  calc
    _ ≤ (W : ℝ) / u * (u / (Nat.lcm W d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (divisibilityProgressionCard u hu.le hW hd s h)
        (by positivity)
    _ = _ := by field_simp

/-- Paper: lem:sg-progressions (Lemma C.2), the coprime case used
for squares of primes above P. No class-dependent constant occurs. -/
theorem coprimeDivisibilityProgressionMass (u : ℝ) (hu : 0 < u)
    {W d : ℕ} (hW : 0 < W) (hd : 0 < d) (hcoprime : W.Coprime d)
    (s h : ℕ) :
    (W : ℝ) / u * ((divisibilityProgression u W s d h).card : ℝ) ≤
      (1 : ℝ) / d + (W : ℝ) / u := by
  have he : (W : ℝ) / (Nat.lcm W d : ℝ) = (1 : ℝ) / d := by
    rw [hcoprime.lcm_eq_mul, Nat.cast_mul]
    have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
    field_simp
  simpa only [he] using divisibilityProgressionMass u hu hW hd s h

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.coprimeDivisibilityProgressionMass
