

import LambertDigits.Applications.Extensions.LucasGreedyBase
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# An elementary proof of the consumed positive-norm beta-integer criterion

Write the two embeddings as y=a+b*q and y'=a+b*beta. Nonnegativity of both
embeddings, with 0<=y<1, forces b>=0 and a<=0. The greedy step has new
coefficient b_next=-a>=0, so its conjugate stays nonnegative. Its conjugate
is at most q*y'. Iterating the conjugate window proves the finite bound.
The elementary parameter argument uses a quantitative induction.
-/

noncomputable section
open Polynomial LambertDigits.Pisot.Geometry

namespace LambertDigits.NumberFields.Galois
namespace PositiveQuadratic

variable {β : ℝ}

def LucasRingPair (β : ℝ) (y y' : ℝ) : Prop :=
  ∃ a b : ℤ,
    y = (a : ℝ) + (b : ℝ) * β⁻¹ ∧
    y' = (a : ℝ) + (b : ℝ) * β

theorem lucasRingPair_int (β : ℝ) (a : ℤ) : LucasRingPair β (a : ℝ) (a : ℝ) := by
  exact ⟨a, 0, by simp, by simp⟩

theorem lucasRingPair_inv :
    LucasRingPair β β⁻¹ β := by
  exact ⟨0, 1, by simp, by simp⟩

theorem lucasRingPair_beta {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) :
    LucasRingPair β β β⁻¹ := by
  refine ⟨k, -1, ?_, ?_⟩ <;> push_cast <;> linarith

theorem LucasRingPair.add {y y' z z' : ℝ}
    (hy : LucasRingPair β y y') (hz : LucasRingPair β z z') :
    LucasRingPair β (y + z) (y' + z') := by
  obtain ⟨a, b, ha, hb⟩ := hy
  obtain ⟨c, d, hc, hd⟩ := hz
  refine ⟨a + c, b + d, ?_, ?_⟩
  · rw [ha, hc]
    push_cast
    ring
  · rw [hb, hd]
    push_cast
    ring

theorem LucasRingPair.mul {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) {y y' z z' : ℝ}
    (hy : LucasRingPair β y y') (hz : LucasRingPair β z z') :
    LucasRingPair β (y * z) (y' * z') := by
  obtain ⟨a, b, ha, hb⟩ := hy
  obtain ⟨c, d, hc, hd⟩ := hz
  have hβ0 : 0 < β := by linarith
  have hprod : β * β⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hβ0)
  have hr : β ^ 2 - (k : ℝ) * β + 1 = 0 := by
    nlinarith [congrArg (fun x : ℝ => β * x) hconj]
  have hrc : (β⁻¹) ^ 2 - (k : ℝ) * β⁻¹ + 1 = 0 := by
    nlinarith [congrArg (fun x : ℝ => β⁻¹ * x) hconj]
  refine ⟨a * c - b * d, a * d + b * c + k * b * d, ?_, ?_⟩
  · rw [ha, hc]
    push_cast
    linear_combination (b : ℝ) * (d : ℝ) * hrc
  · rw [hb, hd]
    push_cast
    linear_combination (b : ℝ) * (d : ℝ) * hr

theorem LucasRingPair.pow {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) {y y' : ℝ}
    (hy : LucasRingPair β y y') (n : ℕ) : LucasRingPair β (y ^ n) (y' ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Int.cast_one] using lucasRingPair_int β 1
  | succ n ih => simpa only [pow_succ] using ih.mul hβ2 hconj hy

theorem lucasRingPair_polynomial {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) (P : Polynomial ℤ) :
    LucasRingPair β (aeval β P)
      (aeval β⁻¹ P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | monomial n a =>
    simpa using
      (lucasRingPair_int β a).mul hβ2 hconj ((lucasRingPair_beta hβ2 hconj).pow hβ2 hconj n)

theorem lucasRingPair_parameters {a b : ℤ} (hβ2 : 2 < β)
    {y y' : ℝ}
    (hy : y = (a : ℝ) + (b : ℝ) * β⁻¹)
    (hy' : y' = (a : ℝ) + (b : ℝ) * β)
    (hyI : y ∈ Set.Ico (0 : ℝ) 1) (hy'0 : 0 ≤ y') :
    0 ≤ b ∧ a ≤ 0 := by
  have hβ0 : 0 < β := by linarith
  have hq0 : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hq1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgap : 1 < β - β⁻¹ := by linarith
  have hrel : y' = y + (b : ℝ) * (β - β⁻¹) := by rw [hy, hy']; ring
  have hb : 0 ≤ b := by
    by_contra hb
    have hbR : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hbR (show 0 ≤ β - β⁻¹ by linarith)
    linarith [hyI.2]
  have ha : a ≤ 0 := by
    by_contra ha
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have hm := mul_nonneg hbR hq0.le
    linarith [hyI.2]
  exact ⟨hb, ha⟩

/-- In the small positive conjugate window the only fractional ring point is zero. -/
theorem lucasRingPair_small_window {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) {y y' : ℝ}
    (hpair : LucasRingPair β y y') (hyI : y ∈ Set.Ico (0 : ℝ) 1)
    (hy'0 : 0 ≤ y') (hy'1 : y' < β) : y = 0 := by
  obtain ⟨a, b, ha, hb⟩ := hpair
  have hparams := lucasRingPair_parameters hβ2 ha hb hyI hy'0
  have hβ0 : 0 < β := by linarith
  have hq0 : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hq1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hrel : y' = y + (b : ℝ) * (β - β⁻¹) := by rw [ha, hb]; ring
  have hb1 : b ≤ 1 := by
    by_contra hn
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have hm := mul_le_mul_of_nonneg_right hbR (show 0 ≤ β - β⁻¹ by linarith)
    change y' < β at hy'1
    nlinarith [hyI.1]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero] at ha hb
    have ha0 : a = 0 := by
      have hal : (0 : ℝ) ≤ a := by linarith [hyI.1]
      have hau : (a : ℝ) < 1 := by linarith [hyI.2]
      have halI : (0 : ℤ) ≤ a := by exact_mod_cast hal
      have hauI : a < 1 := by exact_mod_cast hau
      omega
    simpa only [ha0, Int.cast_zero] using ha
  · simp only [Int.cast_one, one_mul] at ha hb
    have ha0 : a = 0 := by
      have hal : (-1 : ℝ) < a := by linarith [hyI.1]
      have halI : (-1 : ℤ) < a := by exact_mod_cast hal
      omega
    simp only [ha0, Int.cast_zero, zero_add] at hb
    exact (not_lt_of_ge (le_of_eq hb.symm) hy'1).elim

theorem lucasRingPair_step {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) {y y' : ℝ}
    (hpair : LucasRingPair β y y') (hyI : y ∈ Set.Ico (0 : ℝ) 1)
    (hy'0 : 0 ≤ y') :
    LucasRingPair β (betaMap β y)
      (β⁻¹ * y' - ⌊β * y⌋) ∧
    0 ≤ β⁻¹ * y' - ⌊β * y⌋ := by
  obtain ⟨a, b, ha, hb⟩ := hpair
  have hparams := lucasRingPair_parameters hβ2 ha hb hyI hy'0
  let d : ℤ := ⌊β * y⌋
  have hβ0 : 0 < β := by linarith
  have hq1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hprod : β * β⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hβ0)
  have hnew : betaMap β y = ((b - d + k * a : ℤ) : ℝ) + ((-a : ℤ) : ℝ) * β⁻¹ := by
    change β * y - (d : ℝ) = _
    rw [ha]
    push_cast
    calc
      β * ((a : ℝ) + (b : ℝ) * β⁻¹) - (d : ℝ) =
          (a : ℝ) * β + (b : ℝ) * (β * β⁻¹) - (d : ℝ) := by ring
      _ = (a : ℝ) * β + (b : ℝ) - (d : ℝ) := by rw [hprod]; ring
      _ = _ := by linear_combination -(a : ℝ) * hconj
  have hnew' : β⁻¹ * y' - (d : ℝ) =
      ((b - d + k * a : ℤ) : ℝ) + ((-a : ℤ) : ℝ) * β := by
    rw [hb]
    push_cast
    calc
      β⁻¹ * ((a : ℝ) + (b : ℝ) * β) - (d : ℝ) =
          (a : ℝ) * β⁻¹ + (b : ℝ) * (β * β⁻¹) - (d : ℝ) := by ring
      _ = (a : ℝ) * β⁻¹ + (b : ℝ) - (d : ℝ) := by rw [hprod]; ring
      _ = _ := by linear_combination -(a : ℝ) * hconj
  refine ⟨⟨b - d + k * a, -a, hnew, hnew'⟩, ?_⟩
  have heq : β⁻¹ * y' - (d : ℝ) = betaMap β y + ((-a : ℤ) : ℝ) * (β - β⁻¹) := by
    rw [hnew, hnew']
    ring
  rw [heq]
  exact add_nonneg (Int.fract_nonneg _)
    (mul_nonneg (by exact_mod_cast (show 0 ≤ -a by omega)) (by linarith))

theorem lucasRingPair_terminates {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹)
    (n : ℕ) {y y' : ℝ} (hpair : LucasRingPair β y y')
    (hyI : y ∈ Set.Ico (0 : ℝ) 1) (hy'0 : 0 ≤ y')
    (hy'1 : y' < β ^ (n + 1)) :
    (betaMap β)^[n] y = 0 := by
  have hβ0 : 0 < β := by linarith
  induction n generalizing y y' with
  | zero =>
    simpa only [Function.iterate_zero, id_eq] using
      lucasRingPair_small_window hβ2 hconj hpair hyI hy'0 (by simpa using hy'1)
  | succ n ih =>
    have hstep := lucasRingPair_step hβ2 hconj hpair hyI hy'0
    have hd0 : (0 : ℝ) ≤ (⌊β * y⌋ : ℤ) := by
      exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg hβ0.le hyI.1))
    have hbound : β⁻¹ * y' - (⌊β * y⌋ : ℤ) < β ^ (n + 1) := by
      have hh := mul_lt_mul_of_pos_left hy'1 (inv_pos.mpr hβ0)
      have heq : β⁻¹ * β ^ (n + 1 + 1) = β ^ (n + 1) := by
        rw [pow_succ]
        field_simp
      rw [heq] at hh
      linarith
    rw [Function.iterate_succ_apply]
    exact ih hstep.1 (LambertDigits.Pisot.Parry.betaMap_mem_Ico β y) hstep.2 hbound

/-- A polynomial in the positive quadratic ring whose conjugate belongs to
[0,β) has a terminating greedy expansion after every valid radix placement. -/
theorem polynomial_greedy_terminates {k : ℤ}
    (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹)
    (P : Polynomial ℤ)
    (hP0 : 0 ≤ aeval β P) (hP'0 : 0 ≤ aeval β⁻¹ P)
    (hP'1 : aeval β⁻¹ P < β)
    (M : ℕ) (hM : aeval β P / β ^ M < 1) :
    (betaMap β)^[M] (aeval β P / β ^ M) = 0 := by
  have hβ0 : 0 < β := by linarith
  have hpair := (lucasRingPair_polynomial hβ2 hconj P).mul hβ2 hconj
    (lucasRingPair_inv.pow hβ2 hconj M)
  have hpair' : LucasRingPair β (aeval β P / β ^ M)
      (aeval β⁻¹ P * β ^ M) := by
    simpa only [inv_pow, div_eq_mul_inv] using hpair
  have hyI : aeval β P / β ^ M ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hP0 (pow_pos hβ0 M).le, hM⟩
  have hbound : aeval β⁻¹ P * β ^ M < β ^ (M + 1) := by
    have hh := mul_lt_mul_of_pos_right hP'1 (pow_pos hβ0 M)
    simpa only [pow_succ, mul_comm] using hh
  exact lucasRingPair_terminates hβ2 hconj M hpair' hyI
    (mul_nonneg hP'0 (pow_pos hβ0 M).le) hbound

end PositiveQuadratic
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.PositiveQuadratic.polynomial_greedy_terminates
