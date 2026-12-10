import LambertDigits.NumberFields.Binary.Law.ResonanceMarksApproximation

/-! # Residue-class densities as genuine sums of the integer mark densities -/
noncomputable section
open Filter Finset LambertDigits.Binary
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem classDensity_aggregate_marks (r R γ φ : ℕ) (hφ : φ < t) :
    d.classDensity r R γ φ =
      ∑' u : ℤ, if u ≠ 0 ∧ u % ((c ^ r) ^ R : ℕ) = (γ : ℤ) then
        d.markDensity r u φ else 0 := by
  let f : LocalType → ℝ := fun T =>
    if d.classTypePredicate r R γ φ T then
      typeDensity d.fullyActiveFactors (phasePeriod r t) T else 0
  let label : LocalType → ℤ := typePureUnit d.fullyActiveData
  have hs : Summable f := typeDensity_predicate_summable d.fullyActiveFactors
    (d.markPhasePeriod_pos r) (d.classTypePredicate r R γ φ)
  have hg := hs.hasSum.tsum_fiberwise label
  have hφmod : (φ : ℤ) % t = φ := Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast hφ)
  have hfiber (u : ℤ) : (∑' T : label ⁻¹' {u}, f T) =
      if u ≠ 0 ∧ u % ((c ^ r) ^ R : ℕ) = (γ : ℤ) then
        d.markDensity r u φ else 0 := by
    rw [_root_.tsum_subtype]
    by_cases hu : u ≠ 0 ∧ u % ((c ^ r) ^ R : ℕ) = (γ : ℤ)
    · rw [if_pos hu, ← d.fully_active_mark_density,
        pureMarkDensity_eq_tsum_types d.fullyActiveData r (d.markPhasePeriod_pos r)]
      apply tsum_congr
      intro T
      by_cases hT : label T = u
      · have hunit : typePureUnit d.fullyActiveData T = u := hT
        have humod : u % ((c : ℤ) ^ r) ^ R = γ := by
          simpa only [Nat.cast_pow] using hu.2
        simp [Set.indicator, label, f, classTypePredicate, residueMarkPredicate,
          typePureLabel, hunit, hu.1, humod, hφmod]
      · have hunit : typePureUnit d.fullyActiveData T ≠ u := hT
        simp [Set.indicator, label, hunit]
    · rw [if_neg hu]
      rw [← tsum_zero (α := ℝ) (β := LocalType)]
      apply tsum_congr
      intro T
      by_cases hT : label T = u
      · have hp : ¬d.classTypePredicate r R γ φ T := by
          intro hp
          apply hu
          change typePureUnit d.fullyActiveData T ≠ 0 ∧
            typePureUnit d.fullyActiveData T % ((c ^ r) ^ R : ℕ) = γ ∧
              typePurePhase d.fullyActiveData r T = φ at hp
          change label T ≠ 0 ∧ label T % ((c ^ r) ^ R : ℕ) = γ ∧ _ at hp
          have hp' : label T ≠ 0 ∧ label T % ((c ^ r) ^ R : ℕ) = γ :=
            ⟨hp.1, hp.2.1⟩
          simpa only [hT] using hp'
        simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hT,
          if_true, f, if_neg hp]
      · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, hT, if_false]
  calc
    _ = ∑' T : LocalType, f T := by
      rw [d.classDensity_eq_typePredicateDensity,
        typePredicateDensity_eq_tsum d.fullyActiveFactors (d.markPhasePeriod_pos r)]
    _ = ∑' u : ℤ, ∑' T : label ⁻¹' {u}, f T := hg.tsum_eq.symm
    _ = _ := tsum_congr hfiber

#print axioms classDensity_aggregate_marks
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
