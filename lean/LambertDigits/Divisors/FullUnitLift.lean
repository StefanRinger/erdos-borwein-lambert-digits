import LambertDigits.Divisors.FieldUnitFilter

/-! # Exact lifting of the full-unit filter mean

The unit law may be lifted to a common multiple of the cutoff period and
the coupling modulus without changing either marginal mean.
-/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Divisors

/-- The full-unit mean of an affine periodic function reduces exactly
from any multiple of its period. -/
theorem finiteMean_full_unit_periodic_reduce {P Q : ℕ} [NeZero P] [NeZero Q]
    (hPQ : P ∣ Q) (f : ℤ → ℝ) (hf : Function.Periodic f (P : ℤ))
    (b : ℕ) (j : ℤ) :
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
      f ((((b : ZMod Q)*(u : ZMod Q)).val : ℤ)-j)) =
    LambertDigits.Thin.finiteMean univ (fun u : (ZMod P)ˣ =>
      f ((((b : ZMod P)*(u : ZMod P)).val : ℤ)-j)) := by
  have hshift : Function.Periodic (fun n : ℤ => f (n-j)) (P : ℤ) := by
    intro n
    simpa only [show n+(P:ℤ)-j = (n-j)+(P:ℤ) by ring] using hf (n-j)
  have he (u : (ZMod Q)ˣ) :
      f ((((b : ZMod Q)*(u : ZMod Q)).val : ℤ)-j) =
      f ((((b : ZMod P)*(ZMod.unitsMap hPQ u : ZMod P)).val : ℤ)-j) := by
    simpa only [map_mul, map_natCast, ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe] using
      periodic_value_reduce hPQ (fun n : ℤ => f (n-j)) hshift
        ((b : ZMod Q)*(u : ZMod Q))
  exact (LambertDigits.Thin.finiteMean_congr univ (fun u hu => he u)).trans
    (finiteMean_units_reduce hPQ (fun u : (ZMod P)ˣ =>
      f ((((b : ZMod P)*(u : ZMod P)).val : ℤ)-j)))

/-- `thm:pisot-large-divisors`: the field-derived full-unit mean
bound remains unchanged on every common multiple of the cutoff period. -/
theorem field_full_unit_filter_mean_bound_lift {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (hχ : Function.Periodic χ (d : ℤ))
    (hx : LambertDigits.Pisot.Geometry.betaSeries β (fun n => χ (n : ℤ) * LambertDigits.Pisot.Geometry.fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (R b Q : ℕ) [NeZero Q] (j : ℤ), 1 ≤ R → 0 < b → d*R.factorial ∣ Q →
        LambertDigits.Thin.finiteMean univ (fun u : (ZMod Q)ˣ =>
          ‖((q : ℝ) * periodicTraceFilter hβ
            (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
            ((((b : ZMod Q) * (u : ZMod Q)).val : ℤ) - j)
            : UnitAddCircle)‖) ≤
          C * ((b : ℝ) + 1 + (j.natAbs : ℝ)) * (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨q, hq, C, hC, hbound⟩ :=
    field_full_unit_filter_mean_bound hβ hα hα1 hc hS χ d hd hχ hx
  refine ⟨q, hq, C, hC, ?_⟩
  intro R b Q _ j hR hb hPQ
  letI : NeZero (d*R.factorial) := ⟨(Nat.mul_pos hd (Nat.factorial_pos R)).ne'⟩
  let f : ℤ → ℝ := fun m =>
    ‖((q : ℝ) * periodicTraceFilter hβ
      (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n) m : UnitAddCircle)‖
  have hf : Function.Periodic f ((d*R.factorial : ℕ) : ℤ) := by
    intro m
    dsimp only [f]
    rw [periodicTraceFilter_periodic hβ _ (twistedDivisorCutoff_periodic_raw c χ hχ hR)]
  exact (finiteMean_full_unit_periodic_reduce hPQ f hf b j).trans_le (hbound R b j hR hb)

#print axioms finiteMean_full_unit_periodic_reduce
#print axioms field_full_unit_filter_mean_bound_lift

end LambertDigits.Divisors
