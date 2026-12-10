import LambertDigits.Divisors.FieldFilterMean
import LambertDigits.Divisors.PatternCoefficients

/-! # Exact residue-mean invariance under integer observation shifts -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: translating canonical residue
representatives preserves the finite mean of every integer-periodic real function.
-/
theorem finiteMean_periodic_zmod_shift {P : ℕ} [NeZero P]
    (f : ℤ → ℝ) (hf : Function.Periodic f (P : ℤ)) (j : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod P => f ((z.val : ℤ)-j)) =
      LambertDigits.Thin.finiteMean univ (fun z : ZMod P => f (z.val : ℤ)) := by
  have heq (z : ZMod P) : f ((z.val : ℤ)-j) =
      f (((z-(j : ZMod P)).val : ℕ) : ℤ) := by
    apply periodic_eq_of_zmod_eq f hf
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp_rw [heq]
  unfold LambertDigits.Thin.finiteMean
  congr 1
  have hh : (∑ z : ZMod P, f (((z + -(j : ZMod P)).val : ℕ) : ℤ)) =
      ∑ z : ZMod P, f (z.val : ℤ) :=
    Equiv.sum_comp (Equiv.addRight (-(j : ZMod P)))
      (fun z : ZMod P => f (z.val : ℤ))
  simpa only [sub_eq_add_neg] using hh

/-- `eq:pisot-trace-filter`: every observation shift has the
same exact residue mean for the multiplied periodic trace-filter norm.
-/
theorem periodicTraceFilter_norm_shift_mean {β : ℝ} (hβ : IsPisot β)
    (u : ℤ → ℤ) {P : ℕ} [NeZero P] (hu : Function.Periodic u (P : ℤ))
    (q : ℝ) (j : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun z : ZMod P =>
      ‖(q * periodicTraceFilter hβ u ((z.val : ℤ)-j) : UnitAddCircle)‖) =
    LambertDigits.Thin.finiteMean univ (fun z : ZMod P =>
      ‖(q * periodicTraceFilter hβ u (z.val : ℤ) : UnitAddCircle)‖) := by
  refine finiteMean_periodic_zmod_shift
    (fun z : ℤ => ‖(q * periodicTraceFilter hβ u z : UnitAddCircle)‖) ?_ j
  intro z
  dsimp only
  rw [periodicTraceFilter_periodic hβ u hu]

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.finiteMean_periodic_zmod_shift
#print axioms LambertDigits.Divisors.periodicTraceFilter_norm_shift_mean
