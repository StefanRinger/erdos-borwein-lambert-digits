import LambertDigits.NumberFields.Binary.Law.TruncatedPeriods
import LambertDigits.NumberFields.Binary.Law.ResonanceCompletion
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ZetaProfile
import Mathlib.Analysis.SpecificLimits.Normed

/-! # An actual multiplicative profile for the unit marks

Ordinary simple prime factors contribute exactly one. The finitely many
exceptional sites are absorbed by a fixed constant. The higher valuations
have a common geometric majorant with base 3/2, allowing the existing
logarithm-free profile mean bound to be applied.
-/
noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open LambertDigits.Digits.Foundation.Resonant
variable {c t : ℕ} (d : PartiallyActiveData c t)

def unitProfile (v : ℕ) : ℝ :=
  if v ≤ 1 then 1 else d.C * (1 + (v : ℝ)) ^ d.C

theorem unitProfile_nonneg (v : ℕ) : 0 ≤ d.unitProfile v := by
  unfold unitProfile
  split_ifs
  · norm_num
  · exact mul_nonneg (by linarith [d.one_le_C]) (Real.rpow_nonneg (by positivity) _)

theorem unitProfile_zero : d.unitProfile 0 = 1 := by simp [unitProfile]
theorem unitProfile_one : d.unitProfile 1 = 1 := by simp [unitProfile]

theorem exists_unitProfile_geometric_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : ℕ, 2 ≤ v →
      d.unitProfile v ≤ A * (3 / 2 : ℝ) ^ v := by
  let N := ⌈d.C⌉₊
  let f : ℕ → ℝ := fun v => (v : ℝ) ^ N * (2 / 3 : ℝ) ^ v
  have hsum : Summable f := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    norm_num
  have hf : ∀ v, 0 ≤ f v := fun v => by dsimp [f]; positivity
  let A := d.C * (2 : ℝ) ^ N * ∑' v, f v
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (by linarith [d.one_le_C]) (by positivity))
      (tsum_nonneg hf)
  refine ⟨A, hA, ?_⟩
  intro v hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hCN : d.C ≤ (N : ℝ) := Nat.le_ceil _
  have hp : (1 + (v : ℝ)) ^ d.C ≤ (2 : ℝ) ^ N * (v : ℝ) ^ N := by
    calc
      _ ≤ (1 + (v : ℝ)) ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hCN
      _ = (1 + (v : ℝ)) ^ N := Real.rpow_natCast _ _
      _ ≤ (2 * (v : ℝ)) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := mul_pow _ _ _
  have hsingle : f v ≤ ∑' n, f n := hsum.le_tsum v (fun n _ => hf n)
  have hge : (v : ℝ) ^ N ≤ (∑' n, f n) * (3 / 2 : ℝ) ^ v := by
    have hh := mul_le_mul_of_nonneg_right hsingle
      (show 0 ≤ (3 / 2 : ℝ) ^ v by positivity)
    have he : f v * (3 / 2 : ℝ) ^ v = (v : ℝ) ^ N := by
      dsimp only [f]
      rw [mul_assoc, ← mul_pow]
      norm_num
    rwa [he] at hh
  rw [unitProfile, if_neg (show ¬ v ≤ 1 by omega)]
  calc
    _ ≤ d.C * ((2 : ℝ) ^ N * (v : ℝ) ^ N) :=
      mul_le_mul_of_nonneg_left hp (by linarith [d.one_le_C])
    _ ≤ d.C * ((2 : ℝ) ^ N * ((∑' n, f n) * (3 / 2 : ℝ) ^ v)) := by
      gcongr
      linarith [d.one_le_C]
    _ = _ := by dsimp only [A]; ring

def unitExceptionalBound : ℝ := d.C * (2 : ℝ) ^ d.C

theorem one_le_unitExceptionalBound : 1 ≤ d.unitExceptionalBound := by
  apply one_le_mul_of_one_le_of_one_le d.one_le_C
  exact Real.one_le_rpow (by norm_num) (by linarith [d.one_le_C])

theorem ordinary_unit_le_profile (p : ℕ) (hp : Nat.Prime p)
    (hS : p ∉ d.factors.S₀) (v : ℕ) : |(d.u p v : ℝ)| ≤ d.unitProfile v := by
  by_cases hv : v ≤ 1
  · have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl
    · simp [d.ordinary_zero p hp hS, unitProfile]
    · simp [d.ordinary_one_unit p hp hS, unitProfile]
  · simpa only [unitProfile, if_neg hv] using d.unit_growth p hp v

theorem exceptional_unit_le_profile (p : ℕ) (hp : Nat.Prime p) (v : ℕ) :
    |(d.u p v : ℝ)| ≤ d.unitExceptionalBound * d.unitProfile v := by
  have hC : 0 ≤ d.C := by linarith [d.one_le_C]
  by_cases hv : v ≤ 1
  · have hvr : (v : ℝ) ≤ 1 := by exact_mod_cast hv
    rw [unitProfile, if_pos hv, mul_one]
    exact (d.unit_growth p hp v).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith : 1 + (v : ℝ) ≤ 2) hC) hC)
  · have hu : |(d.u p v : ℝ)| ≤ d.unitProfile v := by
      simpa only [unitProfile, if_neg hv] using d.unit_growth p hp v
    exact hu.trans (le_mul_of_one_le_left (d.unitProfile_nonneg v) d.one_le_unitExceptionalBound)

#print axioms exists_unitProfile_geometric_bound
#print axioms ordinary_unit_le_profile
#print axioms exceptional_unit_le_profile
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
