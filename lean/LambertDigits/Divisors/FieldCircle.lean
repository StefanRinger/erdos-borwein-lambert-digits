import LambertDigits.Divisors.TraceKernel

/-! # A common positive denominator for the scalar trace relation -/

noncomputable section
open Filter LambertDigits.Pisot.Geometry
open scoped Classical Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-trace-filter`: integral representatives vanish in
the circle of period one.
-/
theorem intCast_circle_eq_zero (a : ℤ) : ((a : ℝ) : UnitAddCircle) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨a, by simp⟩

/-- `eq:pisot-trace-filter`: base-field membership supplies one
positive denominator whose complete scalar power orbit tends to zero
modulo integers. The denominator is chosen before any residue pattern.
-/
theorem field_exists_positive_denominator {β x : ℝ} (hβ : IsPisot β)
    (hx : x ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :
    ∃ q : ℕ, 0 < q ∧
      Tendsto (fun n : ℕ => ‖(β ^ n * ((q : ℝ) * x) : UnitAddCircle)‖)
        atTop (𝓝 0) := by
  obtain ⟨a, ha, z, hz⟩ := pisot_integer_approximation_of_mem_adjoin hβ hx
  have hn : Tendsto (fun n : ℕ => ‖((a : ℝ) * x * β ^ n : UnitAddCircle)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [norm_zero] using hz.norm)
    intro n
    have heq : ((a : ℝ) * x * β ^ n : UnitAddCircle) =
        (((a : ℝ) * x * β ^ n - (z n : ℝ) : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, intCast_circle_eq_zero, sub_zero]
    rw [heq]
    exact QuotientAddGroup.norm_mk_le_norm
  refine ⟨a.natAbs, Nat.pos_of_ne_zero (fun hh => ha (Int.natAbs_eq_zero.mp hh)), ?_⟩
  have habs : (a.natAbs : ℝ) = |(a : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have heq (n : ℕ) :
      ‖(β ^ n * ((a.natAbs : ℝ) * x) : UnitAddCircle)‖ =
        ‖((a : ℝ) * x * β ^ n : UnitAddCircle)‖ := by
    rw [habs]
    by_cases h : 0 ≤ (a : ℝ)
    · rw [abs_of_nonneg h]
      congr 2
      ring
    · rw [abs_of_neg (lt_of_not_ge h)]
      have hr : β ^ n * (-(a : ℝ) * x) = -((a : ℝ) * x * β ^ n) := by ring
      rw [hr, AddCircle.coe_neg, norm_neg]
  exact hn.congr' (Eventually.of_forall (fun n => (heq n).symm))

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.intCast_circle_eq_zero
#print axioms LambertDigits.Divisors.field_exists_positive_denominator
