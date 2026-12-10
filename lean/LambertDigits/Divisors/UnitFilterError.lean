import LambertDigits.Divisors.PartialUnitTail
import LambertDigits.Divisors.FiniteFilterMoment
import LambertDigits.Divisors.PatternCoefficients

/-! # Actual cutoff-filter errors under finite unit conditions

This module combines the exact weighted tails with the completed scalar
Pisot filter, retaining constants independent of both finite moduli.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: periodic factors preserve the uniform
fractional discarded-tail estimate on every partial-unit sample. -/
theorem partial_units_twisted_cutoff_moment_bound {c : ℕ → ℤ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 < J) (hχ : ∀ n : ℤ, |(χ n : ℝ)| ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℕ) [NeZero P] [NeZero Q]
      (hPQ : P ∣ Q) (R T b : ℕ) (h : ℤ),
      1 ≤ R → R ≤ T → 0 < b → (∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q) →
      LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z : ZMod Q =>
        let n : ℤ := (((b : ZMod Q) * z).val : ℤ) + h
        |((χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n -
          χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n : ℤ) : ℝ)| ^ (α / 4)) ≤
        C * ((b : ℝ) + (h.natAbs : ℝ)) * (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, htail⟩ := partial_units_residueTail_moment_bound hα hα1 hc hS
  refine ⟨J ^ (α/4) * C, mul_pos (Real.rpow_pos_of_pos hJ _) hC, ?_⟩
  intro P Q hP hQ hPQ R T b h hR hRT hb hperiod
  have hη : 0 < α / 4 := by positivity
  have hpoint (z : ZMod Q) :
      (let n : ℤ := (((b : ZMod Q) * z).val : ℤ) + h
       |((χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n -
         χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n : ℤ) : ℝ)| ^ (α / 4)) ≤
      J ^ (α/4) *
        (residueTail c R T Q ((b : ZMod Q) * z + (h : ZMod Q))) ^ (α/4) := by
    dsimp only
    rw [← mul_sub, Int.cast_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _) (hχ _) hη.le)
      (Real.rpow_le_rpow (abs_nonneg _)
        (abs_periodicCutoff_sub_le_residueTail c hRT hperiod ((b : ZMod Q) * z) h) hη.le)
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hJ.le _)
  have hs := LambertDigits.Thin.finiteMean_mono (partialUnitSample hPQ) (fun z hz => hpoint z)
  rw [finiteMean_const_mul] at hs
  have ht := htail P Q hPQ R T b h hR hb
    (fun a ha => hperiod a (by have := (mem_Ioc.mp ha).1; omega) (mem_Ioc.mp ha).2)
  have hscale : (if h = 0 then (b : ℝ) else (h.natAbs : ℝ)) ≤
      (b : ℝ) + (h.natAbs : ℝ) := by
    split_ifs with hh
    · subst h
      simp
    · exact le_add_of_nonneg_left (Nat.cast_nonneg b)
  have hbound := ht.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC.le)
      (Real.rpow_nonneg (Nat.cast_nonneg R) _))
  exact hs.trans ((mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hJ.le _)).trans_eq (by ring))

/-- `thm:pisot-large-divisors`: the whole actual scalar filter has a
uniform one-half cutoff error on each partial-unit law. The conditioning
modulus can therefore be fixed before the upper cutoff is removed. -/
theorem partial_units_filter_difference_bound {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) {J : ℝ} (hJ : 0 < J) (hχ : ∀ n : ℤ, |(χ n : ℝ)| ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P Q : ℕ) [NeZero P] [NeZero Q]
      (hPQ : P ∣ Q) (R T b : ℕ) (j : ℤ),
      1 ≤ R → R ≤ T → 0 < b → (∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q) →
      LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z : ZMod Q =>
        |periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n)
            ((((b : ZMod Q) * z).val : ℤ) - j) -
          periodicTraceFilter hβ (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
            ((((b : ZMod Q) * z).val : ℤ) - j)| ^ (α / 4)) ≤
        C * ((b : ℝ) + 1 + (j.natAbs : ℝ)) * (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, hmoment⟩ := partial_units_twisted_cutoff_moment_bound hα hα1 hc hS χ hJ hχ
  refine ⟨C * traceKernelMoment (η := α/4) hβ,
    mul_pos hC (traceKernelMoment_pos hβ), ?_⟩
  intro P Q hP hQ hPQ R T b j hR hRT hb hperiod
  let C_T : ℝ := J * ∑ a ∈ Icc 1 T, |(c a : ℝ)|
  let C_R : ℝ := J * ∑ a ∈ Icc 1 R, |(c a : ℝ)|
  have hCT : 0 ≤ C_T := mul_nonneg hJ.le (sum_nonneg fun a ha => abs_nonneg _)
  have hCR : 0 ≤ C_R := mul_nonneg hJ.le (sum_nonneg fun a ha => abs_nonneg _)
  have hTbound (n : ℤ) : |((χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n : ℤ) : ℝ)| ≤ C_T := by
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hχ n) (LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le c T n)
      (abs_nonneg _) hJ.le
  have hRbound (n : ℤ) : |((χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n : ℤ) : ℝ)| ≤ C_R := by
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hχ n) (LambertDigits.Pisot.Geometry.abs_periodicDivisorCutoff_real_le c R n)
      (abs_nonneg _) hJ.le
  have hη : 0 < α / 4 := by positivity
  have hη1 : α / 4 ≤ 1 := by linarith
  have hh := finiteMean_traceFilter_difference_le (partialUnitSample hPQ)
    (fun z : ZMod Q => (((b : ZMod Q) * z).val : ℤ)) hβ hη hη1
    (show 0 ≤ C * (R : ℝ) ^ (-(1 : ℝ) / 2) by positivity) (Nat.cast_nonneg b)
    (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c T n)
    (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
    hCT hCR hTbound hRbound
    (fun h => (hmoment P Q hPQ R T b h hR hRT hb hperiod).trans_eq (by ring)) j
  exact hh.trans_eq (by ring)

#print axioms partial_units_twisted_cutoff_moment_bound
#print axioms partial_units_filter_difference_bound

end LambertDigits.Divisors
