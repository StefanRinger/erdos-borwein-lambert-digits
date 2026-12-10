import LambertDigits.Collision.TestFunctions
import LambertDigits.Arithmetic.Model.MinusCollisionTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact Fourier representation of the pair count

This is the binary unmarked case.
The first identity is finite and exact; it needs neither an imported
theorem nor a limiting argument. Removing large gaps and the upper
shifted source endpoint requires separate error estimates.
-/

noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Collision

/-- Orthogonality of the integer Fourier character on every interval of
length one, with the sign convention of the paper. -/
theorem integral_ePhase_integer (k : ℤ) (a : ℝ) :
    (∫ θ in a..(a + 1), ePhase (θ * (k : ℝ))) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  rw [if_neg hk]
  let c : ℂ := (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    apply mul_ne_zero
    · exact_mod_cast (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (show (k : ℝ) ≠ 0 by exact_mod_cast hk))
    · exact Complex.I_ne_zero
  have he (θ : ℝ) : ePhase (θ * (k : ℝ)) = Complex.exp (c * (θ : ℂ)) := by
    unfold ePhase c
    congr 1
    push_cast
    ring
  have hce : Complex.exp c = 1 := by
    change ePhase (k : ℝ) = 1
    rw [ePhase_eq_phaseChar, LambertDigits.Digits.Laws.phaseChar_intCast]
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [mul_add, Complex.exp_add, hce]

/-- The centered frequency convention of Proposition.
-/
theorem integral_ePhase_integer_centered (k : ℤ) :
    (∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ePhase (θ * (k : ℝ))) =
      if k = 0 then 1 else 0 := by
  convert integral_ePhase_integer k (-1 / 2) using 1 <;> norm_num

/-- A finite zero count is the integral of its Fourier characters. -/
theorem finite_count_fourier {ι : Type*} (S : Finset ι) (v : ι → ℤ) :
    ((S.filter fun i => v i = 0).card : ℂ) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ i ∈ S, ePhase (θ * (v i : ℝ)) := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_ePhase_integer_centered]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  · intro i hi
    exact (continuous_ePhase.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _

/-- No truncated subtraction is hidden in natural heights: ω(n)≤n holds
for every source, so equality of heights is equivalent to zero integer
Fourier defect. -/
theorem minus_collision_iff_defect_zero (n m : ℕ) :
    LambertDigits.Arithmetic.Model.hMinus n = LambertDigits.Arithmetic.Model.hMinus m ↔
      (LambertDigits.Arithmetic.Model.omega m : ℤ) - (LambertDigits.Arithmetic.Model.omega n : ℤ) - ((m : ℤ) - (n : ℤ)) = 0 := by
  have hn := LambertDigits.Arithmetic.Model.two_mul_omega_le n
  have hm := LambertDigits.Arithmetic.Model.two_mul_omega_le m
  unfold LambertDigits.Arithmetic.Model.hMinus
  omega

/-- For the plus sign, only the sign of the source gap is reflected
(paper 2774–2784). -/
theorem plus_collision_iff_defect_zero (n m : ℕ) :
    LambertDigits.Arithmetic.Model.hPlus n = LambertDigits.Arithmetic.Model.hPlus m ↔
      (LambertDigits.Arithmetic.Model.omega m : ℤ) - (LambertDigits.Arithmetic.Model.omega n : ℤ) + ((m : ℤ) - (n : ℤ)) = 0 := by
  unfold LambertDigits.Arithmetic.Model.hPlus
  omega

/-- The unordered pair count before truncating by gaps, exactly with
the interface convention. -/
theorem Cminus_fourier (u : ℝ) :
    (LambertDigits.Arithmetic.Model.Cminus u : ℂ) = (1 / (u : ℂ)) *
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ∑ p ∈ ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊) ×ˢ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).filter
          (fun p => p.1 < p.2),
          ePhase (θ * (((LambertDigits.Arithmetic.Model.omega p.2 : ℤ) - (LambertDigits.Arithmetic.Model.omega p.1 : ℤ) -
            ((p.2 : ℤ) - (p.1 : ℤ)) : ℤ) : ℝ)) := by
  let S := ((Ioc ⌊u⌋₊ ⌊2 * u⌋₊) ×ˢ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).filter
    (fun p => p.1 < p.2)
  let v : ℕ × ℕ → ℤ := fun p =>
    (LambertDigits.Arithmetic.Model.omega p.2 : ℤ) - LambertDigits.Arithmetic.Model.omega p.1 - ((p.2 : ℤ) - p.1)
  have hS : S.filter (fun p => v p = 0) =
      LambertDigits.Arithmetic.Model.collisionPairsMinus (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) := by
    ext p
    simp only [S, v, mem_filter, mem_product, LambertDigits.Arithmetic.Model.collisionPairsMinus,
      minus_collision_iff_defect_zero, and_assoc]
  have hf := finite_count_fourier S v
  rw [hS] at hf
  unfold LambertDigits.Arithmetic.Model.Cminus LambertDigits.Arithmetic.Model.intervalCollisionCountMinus
  push_cast
  rw [div_eq_mul_inv, mul_comm, hf]
  simp only [S, v, Int.cast_sub, Int.cast_natCast, one_div]

end LambertDigits.Collision
