import LambertDigits.Thin.SparseConstruction
import LambertDigits.Thin.RankinDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Logarithmic sizes of M and P in Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

/-- The lcm divides the product; an empty support prefix is allowed. -/
theorem supportLcm_le_prod (c : ℕ → ℤ) (K : ℕ) :
    supportLcm c K ≤ ∏ a ∈ supportPrefix c K, a := by
  have hprod : 0 < ∏ a ∈ supportPrefix c K, a := by
    apply Finset.prod_pos
    intro a ha
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  apply Nat.le_of_dvd hprod
  apply Finset.lcm_dvd
  intro a ha
  exact Finset.dvd_prod_of_mem id ha

theorem supportPrefix_card (c : ℕ → ℤ) (K : ℕ) :
    (supportPrefix c K).card = supportCount {a : ℕ | c a ≠ 0} (K : ℝ) := by
  simp only [supportCount, supportPrefix, Nat.floor_natCast, Set.mem_setOf_eq]

/-- The first logarithmic bound in the final paragraph of Lemma.
-/
theorem supportLcm_log_le_supportCount (c : ℕ → ℤ) {K : ℕ} (hK : 1 ≤ K) :
    Real.log (supportLcm c K : ℝ) ≤
      (supportCount {a : ℕ | c a ≠ 0} (K : ℝ) : ℝ) * Real.log (K : ℝ) := by
  have hM : 0 < (supportLcm c K : ℝ) := by exact_mod_cast supportLcm_pos c K
  have hprod : Real.log (supportLcm c K : ℝ) ≤
      Real.log (∏ a ∈ supportPrefix c K, (a : ℝ)) := by
    apply Real.log_le_log hM
    have hR : (supportLcm c K : ℝ) ≤ ((∏ a ∈ supportPrefix c K, a : ℕ) : ℝ) :=
      Nat.cast_le.mpr (supportLcm_le_prod c K)
    simpa only [Nat.cast_prod] using hR
  have ha (a : ℕ) (ha : a ∈ supportPrefix c K) : 1 ≤ a ∧ a ≤ K :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  calc
    Real.log (supportLcm c K : ℝ) ≤
        Real.log (∏ a ∈ supportPrefix c K, (a : ℝ)) := hprod
    _ = ∑ a ∈ supportPrefix c K, Real.log (a : ℝ) := by
      apply Real.log_prod
      intro a ha'
      have hap : 0 < (a : ℝ) := by exact_mod_cast (ha a ha').1
      exact hap.ne'
    _ ≤ ∑ _a ∈ supportPrefix c K, Real.log (K : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha'
      exact Real.log_le_log (by exact_mod_cast (ha a ha').1)
        (Nat.cast_le.mpr (ha a ha').2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, supportPrefix_card]

/-- After applying (9.8), uniformly for every b ≥ K. -/
theorem supportLcm_log_le_sparse_bound (c : ℕ → ℤ) (C_S : ℝ) (hC_S : 0 ≤ C_S)
    (hcount : ∀ V : ℝ, 1 ≤ V →
      (supportCount {a : ℕ | c a ≠ 0} V : ℝ) ≤ C_S * V ^ ((1 : ℝ) / 10))
    {K b : ℕ} (hK : 1 ≤ K) (hKb : K ≤ b) :
    Real.log (supportLcm c K : ℝ) ≤
      C_S * (b : ℝ) ^ ((1 : ℝ) / 10) * Real.log (b : ℝ) := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKbR : (K : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hKb
  have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hKR
  calc
    Real.log (supportLcm c K : ℝ) ≤
        (supportCount {a : ℕ | c a ≠ 0} (K : ℝ) : ℝ) * Real.log (K : ℝ) :=
      supportLcm_log_le_supportCount c hK
    _ ≤ C_S * (K : ℝ) ^ ((1 : ℝ) / 10) * Real.log (K : ℝ) :=
      mul_le_mul_of_nonneg_right (hcount _ hKR) hlogK
    _ ≤ C_S * (b : ℝ) ^ ((1 : ℝ) / 10) * Real.log (b : ℝ) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hKbR (by norm_num)) hC_S
      · exact Real.log_le_log (zero_lt_one.trans_le hKR) hKbR
      · exact hlogK
      · positivity

theorem supportLcm_log_bound_of_sparse (c : ℕ → ℤ)
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ K b : ℕ, 1 ≤ K → K ≤ b →
      Real.log (supportLcm c K : ℝ) ≤ C * (b : ℝ) ^ ((1 : ℝ) / 10) * Real.log (b : ℝ) := by
  obtain ⟨C, hC, hcount⟩ := hS
  exact ⟨C, hC, fun _ _ hK hKb => supportLcm_log_le_sparse_bound c C hC.le hcount hK hKb⟩

theorem smallPrimes_card_le (z : ℕ) : (smallPrimes z).card ≤ z := by
  have hsub : smallPrimes z ⊆ Icc 1 z := by
    intro p hp
    obtain ⟨hpP, hpz⟩ := mem_smallPrimes.mp hp
    exact Finset.mem_Icc.mpr ⟨hpP.pos, hpz⟩
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub

/-- The elementary bound log P ≤ z log z requires no prime number theorem. -/
theorem smallPrimeProduct_log_le {z : ℕ} (hz : 1 ≤ z) :
    Real.log (smallPrimeProduct z : ℝ) ≤ (z : ℝ) * Real.log (z : ℝ) := by
  have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hzR
  have hprod : Real.log (smallPrimeProduct z : ℝ) =
      ∑ p ∈ smallPrimes z, Real.log (p : ℝ) := by
    unfold smallPrimeProduct
    push_cast
    apply Real.log_prod
    intro p hp
    exact_mod_cast (mem_smallPrimes.mp hp).1.ne_zero
  calc
    Real.log (smallPrimeProduct z : ℝ) = ∑ p ∈ smallPrimes z, Real.log (p : ℝ) := hprod
    _ ≤ ∑ _p ∈ smallPrimes z, Real.log (z : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log (by exact_mod_cast (mem_smallPrimes.mp hp).1.pos)
        (Nat.cast_le.mpr (mem_smallPrimes.mp hp).2)
    _ = ((smallPrimes z).card : ℝ) * Real.log (z : ℝ) := by simp
    _ ≤ (z : ℝ) * Real.log (z : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (smallPrimes_card_le z)) hlogz

end LambertDigits.Thin
