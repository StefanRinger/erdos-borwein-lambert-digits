import LambertDigits.Divisors.PartialUnitMean
import LambertDigits.Divisors.PatternCoefficients
import LambertDigits.Divisors.FilterShiftMean

/-! # Exact periodic means under finite unit conditions

Reduction, translation and multiplication are treated on literal finite
residue samples, before the upper cutoff limit is taken.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- Integer-periodic values are unchanged by canonical reduction. -/
theorem periodic_value_reduce {A : Type*} {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (f : ℤ → A) (hf : Function.Periodic f (P : ℤ)) (z : ZMod Q) :
    f (z.val : ℤ) = f ((ZMod.castHom hPQ (ZMod P) z).val : ℤ) := by
  have hz : (z.val : ZMod P) = ((ZMod.castHom hPQ (ZMod P) z).val : ZMod P) := by
    rw [ZMod.natCast_zmod_val]
    have hh := congrArg (ZMod.castHom hPQ (ZMod P)) (ZMod.natCast_zmod_val z)
    simpa only [map_natCast] using hh
  exact periodic_eq_of_zmod_eq (d := P) f hf
    (by simpa only [Int.cast_natCast] using hz)

/-- A uniform residue mean reduces exactly to any divisor modulus. -/
theorem finiteMean_zmod_reduce {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (f : ZMod P → ℝ) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod Q => f (ZMod.castHom hPQ (ZMod P) z)) =
      LambertDigits.Thin.finiteMean univ f := by
  obtain ⟨k, hk, hfib⟩ := LambertDigits.Thin.zmod_castHom_constant_fibers hPQ
  exact finiteMean_comp_of_constant_fibers univ univ (ZMod.castHom hPQ (ZMod P))
    hk (fun z hz => mem_univ _) (fun z hz => hfib z) f

/-- The uniform mean of a periodic function is independent of the
chosen multiple of its period. -/
theorem finiteMean_periodic_reduce {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (f : ℤ → ℝ) (hf : Function.Periodic f (P : ℤ)) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod Q => f (z.val : ℤ)) =
      LambertDigits.Thin.finiteMean univ (fun z : ZMod P => f (z.val : ℤ)) := by
  have he := LambertDigits.Thin.finiteMean_congr (univ : Finset (ZMod Q))
    (fun z hz => periodic_value_reduce hPQ f hf z)
  exact he.trans (finiteMean_zmod_reduce hPQ (fun z : ZMod P => f (z.val : ℤ)))

/-- Translation permutes a finite uniform residue sample. -/
theorem finiteMean_zmod_add {Q : ℕ} [NeZero Q] (f : ZMod Q → ℝ) (a : ZMod Q) :
    LambertDigits.Thin.finiteMean univ (fun z => f (z+a)) = LambertDigits.Thin.finiteMean univ f := by
  unfold LambertDigits.Thin.finiteMean
  congr 1
  exact Equiv.sum_comp (Equiv.addRight a) f

/-- Shifting a periodic function does not change its full period mean. -/
theorem finiteMean_periodic_shift {Q : ℕ} [NeZero Q]
    (f : ℤ → ℝ) (hf : Function.Periodic f (Q : ℤ)) (j : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod Q => f ((z.val : ℤ)-j)) =
      LambertDigits.Thin.finiteMean univ (fun z : ZMod Q => f (z.val : ℤ)) := by
  exact finiteMean_periodic_zmod_shift f hf j

/-- At the conditioning period, the partially conditioned affine mean
is exactly the full-unit mean, including its integer shift. -/
theorem partial_unit_periodic_mean {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (f : ℤ → ℝ) (hf : Function.Periodic f (P : ℤ))
    (b : ℕ) (j : ℤ) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ)
        (fun z : ZMod Q => f ((((b : ZMod Q)*z).val : ℤ)-j)) =
      LambertDigits.Thin.finiteMean univ (fun u : (ZMod P)ˣ =>
        f ((((b : ZMod P)*(u : ZMod P)).val : ℤ)-j)) := by
  have hshift : Function.Periodic (fun n : ℤ => f (n-j)) (P : ℤ) := by
    intro n
    simpa only [show n+(P:ℤ)-j = (n-j)+(P:ℤ) by ring] using hf (n-j)
  have he (z : ZMod Q) : f ((((b : ZMod Q)*z).val : ℤ)-j) =
      f ((((b : ZMod P)*ZMod.castHom hPQ (ZMod P) z).val : ℤ)-j) := by
    simpa only [map_mul, map_natCast] using
      periodic_value_reduce hPQ (fun n : ℤ => f (n-j)) hshift ((b : ZMod Q)*z)
  exact (LambertDigits.Thin.finiteMean_congr (partialUnitSample hPQ) (fun z hz => he z)).trans
    (partial_unit_mean_reduce hPQ (fun z : ZMod P => f ((((b : ZMod P)*z).val : ℤ)-j)))

/-- Multiplication by a positive divisor of Q costs at most its index
in a nonnegative full residue mean. -/
theorem finiteMean_mul_le_index {b Q : ℕ} [NeZero b] [NeZero Q]
    (hbQ : b ∣ Q) (F : ZMod Q → ℝ) (hF : ∀ z, 0 ≤ F z) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod Q => F ((b : ZMod Q)*z)) ≤
      (b : ℝ) * LambertDigits.Thin.finiteMean univ F := by
  have he := finiteMean_affine_residueClass hbQ (0 : ZMod b) (0 : ZMod Q)
    (by simp) F
  simp only [zero_add] at he
  rw [he]
  exact residueClass_mean_le_index_mul hbQ 0 F hF

/-- The complete density cost of a fixed partial-unit condition and
multiplication by b is at most P*b, independent of the ambient modulus. -/
theorem partial_unit_mul_mean_le_index {P b Q : ℕ} [NeZero P] [NeZero b] [NeZero Q]
    (hPQ : P ∣ Q) (hbQ : b ∣ Q) (F : ZMod Q → ℝ) (hF : ∀ z, 0 ≤ F z) :
    LambertDigits.Thin.finiteMean (partialUnitSample hPQ) (fun z : ZMod Q => F ((b : ZMod Q)*z)) ≤
      ((P : ℝ)*(b : ℝ)) * LambertDigits.Thin.finiteMean univ F := by
  exact (partial_unit_mean_le_index hPQ (fun z => F ((b : ZMod Q)*z)) (fun z => hF _)).trans
    ((mul_le_mul_of_nonneg_left (finiteMean_mul_le_index hbQ F hF) (Nat.cast_nonneg P)).trans_eq
      (by ring))

#print axioms periodic_value_reduce
#print axioms finiteMean_zmod_reduce
#print axioms finiteMean_periodic_reduce
#print axioms finiteMean_zmod_add
#print axioms finiteMean_periodic_shift
#print axioms partial_unit_periodic_mean
#print axioms finiteMean_mul_le_index
#print axioms partial_unit_mul_mean_le_index

end LambertDigits.Divisors
