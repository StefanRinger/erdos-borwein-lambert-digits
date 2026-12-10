import LambertDigits.Divisors.UnitFilterLimit

/-! # The common field denominator on every finite unit law

The denominator is chosen from the actual series before all cutoffs,
centre multipliers and observation shifts.
-/

noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `thm:pisot-large-divisors`: membership of the actual twisted
series in the Pisot field forces uniformly vanishing circle means of
the genuine cutoff filters under every finite full-unit law. -/
theorem field_full_unit_filter_mean_bound {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    {c : ℕ → ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hc : HasLargeDivisorMoment c α)
    (hS : LambertDigits.Thin.HasSparseSupport (Function.support c))
    (χ : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (hχ : Function.Periodic χ (d : ℤ))
    (hx : LambertDigits.Pisot.Geometry.betaSeries β (fun n => χ (n : ℤ) * LambertDigits.Pisot.Geometry.fullDivisorSum c n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (R b : ℕ) (j : ℤ), 1 ≤ R → 0 < b →
        letI : NeZero (d * R.factorial) := ⟨(Nat.mul_pos hd (Nat.factorial_pos R)).ne'⟩
        LambertDigits.Thin.finiteMean univ (fun u : (ZMod (d * R.factorial))ˣ =>
          ‖((q : ℝ) * periodicTraceFilter hβ
            (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
            ((((b : ZMod (d * R.factorial)) * (u : ZMod (d * R.factorial))).val : ℤ) - j)
            : UnitAddCircle)‖) ≤
          C * ((b : ℝ) + 1 + (j.natAbs : ℝ)) * (R : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨t, ht, htail⟩ := hc
  have hc' : HasLargeDivisorMoment c α := ⟨t, ht, htail⟩
  obtain ⟨q, hq, C₀, hC₀, hglobal⟩ :=
    twisted_divisor_field_filter_means hβ hα hα1 hc' t htail χ d hd hχ hx
  let χ' : ℤ → ℤ := fun n => (q : ℤ) * χ n
  have hχ' : Function.Periodic χ' (d : ℤ) := by
    intro n
    dsimp [χ']
    rw [hχ n]
  have he (R : ℕ) (m : ℤ) :
      periodicTraceFilter hβ (fun n => χ' n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n) m =
        (q : ℝ) * periodicTraceFilter hβ
          (fun n => χ n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n) m := by
    simp only [χ', mul_assoc, periodicTraceFilter_int_mul, Int.cast_natCast]
  have hε : Tendsto (fun R => C₀ * t R) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul C₀
  have hglobal' (R : ℕ) (hR : 1 ≤ R) :
      letI : NeZero (d * R.factorial) := ⟨(Nat.mul_pos hd (Nat.factorial_pos R)).ne'⟩
      LambertDigits.Thin.finiteMean univ (fun z : ZMod (d * R.factorial) =>
        ‖(periodicTraceFilter hβ (fun n => χ' n * LambertDigits.Pisot.Geometry.periodicDivisorCutoff c R n)
          (z.val : ℤ) : UnitAddCircle)‖) ≤ C₀ * t R := by
    simp_rw [he]
    cases R with
    | zero => omega
    | succ n => exact hglobal n
  obtain ⟨C, hC, hbound⟩ := full_unit_filter_mean_bound hβ hα hα1 hc' hS χ' d hd hχ'
    (fun R => C₀ * t R) hε hglobal'
  refine ⟨q, hq, C, hC, ?_⟩
  intro R b j hR hb
  simpa only [he] using hbound R b j hR hb

#print axioms field_full_unit_filter_mean_bound

end LambertDigits.Divisors
