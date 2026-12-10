import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-! # Finite probability data in nats

All sums are finite. `kl` is used as relative entropy only
under an explicitly stated absolute-continuity assumption. The zero summand is exactly zero because of the factor `p a`.
-/

noncomputable section
open scoped BigOperators Classical

namespace LambertDigits.Probability

/-- A real probability law on a finite alphabet. -/
structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  sum_eq_one : ∑ a, mass a = 1

/-- Finite expectation under the specified weights. -/
def expectation {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ a, p a * f a

/-- Absolute continuity of finite real weights, in the direction `p ≪ q`. -/
def absoluteContinuous {α : Type*} (p q : α → ℝ) : Prop :=
  ∀ a, p a ≠ 0 → q a ≠ 0

/-- Relative entropy in nats. Without absolute continuity this is only
a real formula; no theorem then interprets it as finite KL divergence. -/
def kl {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Image weights of a map between finite alphabets. -/
def imageWeight {α β : Type*} [Fintype α] (p : α → ℝ) (f : α → β) (b : β) : ℝ :=
  by classical exact ∑ a, if f a = b then p a else 0

/-- Binary entropy, with `h(0) = h(1) = 0` because `Real.log 0 = 0`. -/
def binaryEntropy (u : ℝ) : ℝ :=
  -u * Real.log u - (1 - u) * Real.log (1 - u)

@[simp] theorem binary_entropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

@[simp] theorem binary_entropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

@[simp] theorem expectation_zero {α : Type*} [Fintype α] (p : α → ℝ) :
    expectation p (fun _ => 0) = 0 := by simp [expectation]

@[simp] theorem expectation_constant {α : Type*} [Fintype α]
    (p : Law α) (c : ℝ) : expectation p.mass (fun _ => c) = c := by
  simp only [expectation, ← Finset.sum_mul, p.sum_eq_one, one_mul]

theorem expectation_nonneg {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) : 0 ≤ expectation p f := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (hf a)

theorem expectation_mono {α : Type*} [Fintype α] {p f g : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hfg : ∀ a, f a ≤ g a) :
    expectation p f ≤ expectation p g := by
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hp a)

theorem expectation_add {α : Type*} [Fintype α] (p f g : α → ℝ) :
    expectation p (fun a => f a + g a) = expectation p f + expectation p g := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_sub {α : Type*} [Fintype α] (p f g : α → ℝ) :
    expectation p (fun a => f a - g a) = expectation p f - expectation p g := by
  simp [expectation, mul_sub, Finset.sum_sub_distrib]

theorem expectation_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : β → α → ℝ) :
    expectation p (fun x => ∑ b, f b x) = ∑ b, expectation p (f b) := by
  simp only [expectation, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expectation_const_mul {α : Type*} [Fintype α]
    (p f : α → ℝ) (c : ℝ) :
    expectation p (fun x => c * f x) = c * expectation p f := by
  simp only [expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expectation_div_const {α : Type*} [Fintype α]
    (p f : α → ℝ) (c : ℝ) :
    expectation p (fun x => f x / c) = expectation p f / c := by
  simp only [expectation, div_eq_mul_inv, mul_assoc, Finset.sum_mul]

end LambertDigits.Probability
