/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.FiniteProbability
import Mathlib.Analysis.Complex.Basic

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable def complexAverage {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (F : α → ℂ) : ℂ :=
  ∑ x, (μ.weight x : ℂ) * F x

@[simp] theorem complexAverage_const {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (c : ℂ) : complexAverage μ (fun _ => c) = c := by
  simp [complexAverage, ← sum_mul, ← Complex.ofReal_sum, μ.total]

theorem complexAverage_mul_const {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (F : α → ℂ) (c : ℂ) :
    complexAverage μ (fun x => F x * c) = complexAverage μ F * c := by
  simp only [complexAverage, mul_assoc, sum_mul]

theorem complexAverage_const_mul {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (c : ℂ) (F : α → ℂ) :
    complexAverage μ (fun x => c * F x) = c * complexAverage μ F := by
  unfold complexAverage
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem complexAverage_sum {α ι : Type*} [Fintype α]
    (μ : FiniteLaw α) (s : Finset ι) (F : ι → α → ℂ) :
    complexAverage μ (fun x => ∑ i ∈ s, F i x) =
      ∑ i ∈ s, complexAverage μ (F i) := by
  simp only [complexAverage, mul_sum]
  rw [sum_comm]

theorem complexAverage_sub {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (F G : α → ℂ) :
    complexAverage μ (fun x => F x - G x) =
      complexAverage μ F - complexAverage μ G := by
  simp [complexAverage, mul_sub, sum_sub_distrib]

theorem complexAverage_norm_le {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (F : α → ℂ) :
    ‖complexAverage μ F‖ ≤ μ.average (fun x => ‖F x‖) := by
  apply (norm_sum_le _ _).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (μ.nonneg x)]

theorem complexAverage_norm_le_const {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (F : α → ℂ) (C : ℝ) (hF : ∀ x, ‖F x‖ ≤ C) :
    ‖complexAverage μ F‖ ≤ C := by
  apply (complexAverage_norm_le μ F).trans
  exact (μ.average_mono hF).trans_eq (μ.average_const C)

/-- The two factors are averaged using separate draws. -/
theorem complexAverage_independent_pair {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (F : α → ℂ) (G : β → ℂ) :
    complexAverage (μ.product ν) (fun x => F x.1 * G x.2) =
      complexAverage μ F * complexAverage ν G := by
  simp only [complexAverage, FiniteLaw.product, Fintype.sum_prod_type,
    Complex.ofReal_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem complexAverage_independent_product {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → FiniteLaw α) (F : ι → α → ℂ) :
    complexAverage (FiniteLaw.independent μ) (fun x => ∏ i, F i (x i)) =
      ∏ i, complexAverage (μ i) (F i) := by
  simp only [complexAverage, FiniteLaw.independent, Complex.ofReal_prod,
    ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => ((μ i).weight x : ℂ) * F i x)).symm

/-- Every point of the closed unit disk is the mean of two antipodal unit
values. At zero, the chosen direction is one. -/
noncomputable def unitDirection (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

@[simp] theorem norm_unitDirection (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · simp [unitDirection, hz, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z), norm_ne_zero_iff.mpr hz]

theorem norm_mul_unitDirection (z : ℂ) : (‖z‖ : ℂ) * unitDirection z = z := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    simp only [unitDirection, hz, ↓reduceIte]
    field_simp [hn]
    <;> ring

noncomputable def unitCoin (z : ℂ) (b : Bool) : ℂ :=
  if b then unitDirection z else -unitDirection z

@[simp] theorem norm_unitCoin (z : ℂ) (b : Bool) : ‖unitCoin z b‖ = 1 := by
  cases b <;> simp [unitCoin]

noncomputable def unitCoinLaw (z : ℂ) (hz : ‖z‖ ≤ 1) : FiniteLaw Bool where
  weight b := if b then (1 + ‖z‖) / 2 else (1 - ‖z‖) / 2
  nonneg b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact div_nonneg (sub_nonneg.mpr hz) (by norm_num)
    · simp only [↓reduceIte]
      positivity
  total := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    ring

@[simp] theorem complexAverage_unitCoin (z : ℂ) (hz : ‖z‖ ≤ 1) :
    complexAverage (unitCoinLaw z hz) (unitCoin z) = z := by
  unfold complexAverage
  simp only [Fintype.sum_bool, unitCoinLaw, unitCoin, Bool.false_eq_true, ↓reduceIte]
  push_cast
  calc
    _ = (‖z‖ : ℂ) * unitDirection z := by ring
    _ = z := norm_mul_unitDirection z

/-- A common draw would be invalid: even with mean zero,
the square of a common draw equals one. -/
theorem same_unitCoin_draw_does_not_factor :
    complexAverage (unitCoinLaw 0 (by norm_num))
      (fun b => unitCoin 0 b * unitCoin 0 b) = 1 ∧
      complexAverage (unitCoinLaw 0 (by norm_num)) (unitCoin 0) *
        complexAverage (unitCoinLaw 0 (by norm_num)) (unitCoin 0) = 0 := by
  constructor
  · norm_num [complexAverage, Fintype.sum_bool, unitCoinLaw, unitCoin, unitDirection]
  · simp

end LambertDigits.Correlation.Construction
