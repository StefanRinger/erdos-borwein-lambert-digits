import LambertDigits.Sieve.SieveHelpersGeometry
import LambertDigits.Resonance.ZeroBlocks.Exponential

/-! Fixed resonance parameters and offset incongruence, before the the corresponding statement call.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Sieve.RelativeSieve

/-- The fixed choice k=L², u=k² has the required sieve level for L≥22. -/
theorem squared_sieve_level {L : ℕ} (hL : 22 ≤ L) :
    480 * (L ^ 2) + 16 ≤ (L ^ 2) ^ 2 := by
  have hL2 : 484 ≤ L ^ 2 := by nlinarith
  have hmul := Nat.mul_le_mul_left (L ^ 2) hL2
  nlinarith

/-- The relative the corresponding statement error at even order 60k has the paper's exponential size.
-/
theorem resonance_sieve_epsilon {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k) :
    sieveEpsilon m (60 * k) ≤ Real.exp (-100 * (k : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hm' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hm
  have he2 : Real.exp 2 ≤ (9 : ℝ) := by
    calc
      Real.exp 2 = (Real.exp 1) ^ 2 := by simpa using Real.exp_nat_mul (1 : ℝ) 2
      _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 2
      _ = 9 := by norm_num
  have hratio : Real.exp 1 * (m : ℝ) / (60 * k) ≤ Real.exp (-2) := by
    have hten : Real.exp 1 * (m : ℝ) / (60 * k) ≤ (1 / 10 : ℝ) := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 60 * k)).2
      have hh := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Nat.cast_nonneg m)
      nlinarith
    apply hten.trans
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos 2) (he2.trans (by norm_num))
  have h4 : (4 : ℝ) ≤ Real.exp (2 * k) := by
    have he : (4 : ℝ) ≤ Real.exp 2 := by
      have hh := Real.exp_one_gt_two
      have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by simpa using Real.exp_nat_mul (1 : ℝ) 2
      rw [heq]
      nlinarith
    exact he.trans (Real.exp_le_exp.mpr (by linarith))
  unfold sieveEpsilon
  push_cast
  calc
    4 * Real.exp (2 * (m : ℝ)) * (Real.exp 1 * m / (60 * k)) ^ (60 * k) ≤
        Real.exp (2 * k) * Real.exp (4 * k) * (Real.exp (-2)) ^ (60 * k) := by
      apply mul_le_mul
      · exact mul_le_mul h4 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
      · exact pow_le_pow_left₀ (by positivity) hratio _
      · positivity
      · positivity
    _ = Real.exp (-114 * (k : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp (-100 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- Distinct offsets in [0,S] remain distinct modulo every prime p>S. -/
theorem offsets_incongruent {m S p : ℕ} (h : Fin m → ℕ)
    (hh : Function.Injective h) (hS : ∀ i, h i ≤ S) (hp : S < p) :
    ∀ i j : Fin m, i ≠ j → ¬Int.ModEq (p : ℤ) (h i) (h j) := by
  intro i j hij hmod
  have hnat := Int.natCast_modEq_iff.mp hmod
  exact hij (hh (hnat.eq_of_lt_of_lt ((hS i).trans_lt hp) ((hS j).trans_lt hp)))

#print axioms squared_sieve_level
#print axioms resonance_sieve_epsilon
#print axioms offsets_incongruent
end LambertDigits.Resonance.ZeroBlocks
