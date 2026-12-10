import LambertDigits.NumberFields.Binary.LawFoundations
import LambertDigits.Binary.PureDensities

/-!
# Fully active completion solely for the circle distribution

Only the ordinary values at valuation one are completed. Marks and
exponents modulo t agree exactly. No equality of coefficients, heights,
or series is asserted or needed.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Ordinary simple factors always have unit mark one. -/
theorem ordinary_one_unit (p : ℕ) (hp : Nat.Prime p)
    (hS : p ∉ d.factors.S₀) : d.u p 1 = 1 := by
  by_cases hP : p ∈ d.factors.P₀
  · exact (d.ordinary_one_active p hP).2
  · exact (d.ordinary_one_inactive p hp hS hP).2

/-- For model purposes, all ordinary first factors are set to c^t. -/
def fullyActiveFactors : LambertDigits.Binary.GeneralLocalData (c ^ t) where
  two_le_a := d.factors.two_le_a
  S₀ := d.factors.S₀
  S₀_prime := d.factors.S₀_prime
  G := fun p v => if v = 1 then (c ^ t : ℕ) else d.factors.G p v
  H := d.factors.H
  G_zero := by
    intro p hp hS
    simpa using d.factors.G_zero p hp hS
  G_one := by intro p hp hS; simp
  H_zero := d.factors.H_zero
  K := max d.factors.K (c ^ t : ℕ)
  two_le_K := d.factors.two_le_K.trans (le_max_left _ _)
  C := d.factors.C
  one_le_C := d.factors.one_le_C
  G_growth := by
    intro p hp hS v
    by_cases hv : v = 1
    · subst v
      rw [if_pos rfl, pow_one]
      change |((c ^ t : ℕ) : ℝ)| ≤ max d.factors.K ((c ^ t : ℕ) : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_max_right _ _
    · simp only [if_neg hv]
      exact (d.factors.G_growth p hp hS v).trans
        (pow_le_pow_left₀ (by linarith [d.factors.two_le_K]) (le_max_left _ _) _)
  H_growth := by
    intro p hp v
    apply (d.factors.H_growth p hp v).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [d.factors.two_le_K]) (le_max_left _ _) _)
      (by linarith [d.factors.one_le_C p hp])

/-- Completed local exponent; the exceptional factors remain unchanged. -/
def fullyActiveExponent (p v : ℕ) : ℕ :=
  if p ∉ d.factors.S₀ ∧ v = 1 then t else d.e p v

theorem fully_active_local_factor_eq (p v : ℕ)
    (h : ¬ (p ∉ d.factors.S₀ ∧ v = 1)) :
    d.fullyActiveFactors.localFactor p v = d.factors.localFactor p v := by
  by_cases hS : p ∈ d.factors.S₀
  · simp [LambertDigits.Binary.GeneralLocalData.localFactor, PartiallyActiveFactors.localFactor,
      fullyActiveFactors, hS]
  · have hv : v ≠ 1 := fun hv => h ⟨hS, hv⟩
    simp [LambertDigits.Binary.GeneralLocalData.localFactor, PartiallyActiveFactors.localFactor,
      fullyActiveFactors, hS, hv]

theorem fully_active_local_factor_one (p : ℕ) (hS : p ∉ d.factors.S₀) :
    d.fullyActiveFactors.localFactor p 1 = (c : ℤ) ^ t := by
  simp [LambertDigits.Binary.GeneralLocalData.localFactor, fullyActiveFactors, hS]

/-- Fully active pure data with the same unit factors. -/
def fullyActiveData : LambertDigits.Binary.PureLocalData d.fullyActiveFactors where
  e := d.fullyActiveExponent
  u := d.u
  factor := by
    intro p hp v
    by_cases h : p ∉ d.factors.S₀ ∧ v = 1
    · rcases h with ⟨hS, rfl⟩
      rw [d.fully_active_local_factor_one p hS]
      simp [fullyActiveExponent, hS, d.ordinary_one_unit p hp hS]
    · rw [d.fully_active_local_factor_eq p v h]
      simpa only [fullyActiveExponent, if_neg h] using d.factor p hp v
  zero := by
    intro p hp v hz
    by_cases h : p ∉ d.factors.S₀ ∧ v = 1
    · rcases h with ⟨hS, rfl⟩
      rw [d.fully_active_local_factor_one p hS] at hz
      have hc : (c : ℤ) ≠ 0 := by
        have hc0 : c ≠ 0 := by have := d.two_le_c; omega
        exact_mod_cast hc0
      exact False.elim ((pow_ne_zero _ hc) hz)
    · rw [d.fully_active_local_factor_eq p v h] at hz
      simpa only [fullyActiveExponent, if_neg h] using d.zero p hp v hz
  unit := by
    intro p hp v hz
    by_cases h : p ∉ d.factors.S₀ ∧ v = 1
    · rcases h with ⟨hS, rfl⟩
      rw [d.ordinary_one_unit p hp hS]
      exact Nat.coprime_one_left c
    · rw [d.fully_active_local_factor_eq p v h] at hz
      exact d.unit p hp v hz
  ordinary_zero := by
    intro p hp hS
    simpa [fullyActiveExponent] using d.ordinary_zero p hp hS
  ordinary_one := by
    intro p hp hS
    change p ∉ d.factors.S₀ at hS
    exact ⟨by simp [fullyActiveExponent, hS], d.ordinary_one_unit p hp hS⟩
  C := max d.C (t : ℝ)
  one_le_C := d.one_le_C.trans (le_max_left _ _)
  exponent_ordinary := by
    intro p hp hS v
    change p ∉ d.factors.S₀ at hS
    by_cases hv : v = 1
    · subst v
      simpa [fullyActiveExponent, hS] using (le_max_right d.C (t : ℝ))
    · simp only [fullyActiveExponent, hv, and_false, if_false]
      exact (d.exponent_ordinary p hp hS v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  exponent_exceptional := by
    intro p hp v
    change p ∈ d.factors.S₀ at hp
    simp only [fullyActiveExponent, hp, not_true_eq_false, false_and, if_false]
    exact (d.exponent_exceptional p hp v).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
  unit_growth := by
    intro p hp v
    apply (d.unit_growth p hp v).trans
    apply mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) v]) (le_max_left _ _))
      (Real.rpow_nonneg (by positivity) _)
      (le_trans (by linarith [d.one_le_C]) (le_max_left _ _))

@[simp] theorem fully_active_unit_mark (n : ℕ) :
    d.fullyActiveData.unitMark n = d.unitMark n := rfl

theorem completed_local_exponent_mod_eq (p : ℕ) (hp : Nat.Prime p) (v : ℕ) :
    Int.ModEq (t : ℤ) (d.fullyActiveExponent p v : ℤ) (d.e p v : ℤ) := by
  by_cases h : p ∉ d.factors.S₀ ∧ v = 1
  · rcases h with ⟨hS, rfl⟩
    by_cases hP : p ∈ d.factors.P₀
    · simp [fullyActiveExponent, hS, (d.ordinary_one_active p hP).1, Int.ModEq]
    · simp [fullyActiveExponent, hS, (d.ordinary_one_inactive p hp hS hP).1,
        Int.ModEq]
  · simp only [fullyActiveExponent, if_neg h]
    exact Int.ModEq.rfl

private theorem sum_modEq (A : Finset ℕ) (f g : ℕ → ℤ) (m : ℤ)
    (h : ∀ p ∈ A, Int.ModEq m (f p) (g p)) :
    Int.ModEq m (∑ p ∈ A, f p) (∑ p ∈ A, g p) := by
  induction A using Finset.induction_on with
  | empty => exact Int.ModEq.rfl
  | @insert p A hp ih =>
      simpa only [Finset.sum_insert hp] using
        (h p (Finset.mem_insert_self p A)).add
          (ih (fun q hq => h q (Finset.mem_insert_of_mem hq)))

theorem completed_exponent_mod_eq (n : ℕ) :
    Int.ModEq (t : ℤ) (d.fullyActiveData.exponent n : ℤ) (d.exponent n : ℤ) := by
  have hS := sum_modEq d.factors.S₀
    (fun p => (d.fullyActiveExponent p (n.factorization p) : ℤ))
    (fun p => (d.e p (n.factorization p) : ℤ)) t
    (fun p hp => d.completed_local_exponent_mod_eq p (d.factors.S₀_prime p hp) _)
  have hO := sum_modEq (n.factorization.support \ d.factors.S₀)
    (fun p => (d.fullyActiveExponent p (n.factorization p) : ℤ))
    (fun p => (d.e p (n.factorization p) : ℤ)) t (by
      intro p hp
      exact d.completed_local_exponent_mod_eq p
        (Nat.prime_of_mem_primeFactors (by
          simpa only [Nat.support_factorization] using (Finset.mem_sdiff.mp hp).1)) _)
  simpa only [LambertDigits.Binary.PureLocalData.exponent, PartiallyActiveData.exponent,
    fullyActiveData, fullyActiveFactors, Nat.cast_add, Nat.cast_sum] using hS.add hO

theorem fully_active_phase (r n : ℕ) :
    ((d.fullyActiveData.exponent n : ℤ) - (r : ℤ) * n) % t =
      ((d.exponent n : ℤ) - (r : ℤ) * n) % t := by
  exact (d.completed_exponent_mod_eq n).sub Int.ModEq.rfl

@[simp] theorem fully_active_mark_density (r : ℕ) (u φ : ℤ) :
    LambertDigits.Binary.pureMarkDensity d.fullyActiveData r u φ = d.markDensity r u φ := by
  unfold LambertDigits.Binary.pureMarkDensity PartiallyActiveData.markDensity
  congr 1
  funext n
  rw [d.fully_active_unit_mark, d.fully_active_phase]

@[simp] theorem fully_active_rate (r ψ : ℕ) (i : partiallyActiveIndex r) :
    LambertDigits.Binary.pureRate d.fullyActiveData ψ i = d.rate r ψ i := by
  simp only [LambertDigits.Binary.pureRate, PartiallyActiveData.rate, d.fully_active_mark_density]

/-- Exact model equality, with no assertion about the arithmetic series. -/
theorem circle_measure_eq_fully_active (r ψ : ℕ) :
    d.circleMeasure r ψ = LambertDigits.Binary.pureCircleMeasure (r := r) d.fullyActiveData ψ := by
  unfold PartiallyActiveData.circleMeasure LambertDigits.Binary.pureCircleMeasure
  simp only [d.fully_active_rate]

/-- The density notion is an actual limit, not merely a liminf. -/
theorem markProportion_tendsto (r : ℕ) (u φ : ℤ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => d.unitMark n = u ∧
      ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t)) atTop
      (𝓝 (d.markDensity r u φ)) := by
  have ht : 0 < t := by have := d.one_le_t; omega
  have hq : 0 < LambertDigits.Binary.phasePeriod r t := Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  simpa only [d.fully_active_unit_mark, d.fully_active_phase, d.fully_active_mark_density]
    using LambertDigits.Binary.pureMarkProportion_tendsto d.fullyActiveData r hq u φ

#print axioms fullyActiveData
#print axioms fully_active_unit_mark
#print axioms completed_exponent_mod_eq
#print axioms fully_active_mark_density
#print axioms markProportion_tendsto

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
