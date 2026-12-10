import LambertDigits.Pisot.Geometry.Definitions

/-!
# The Parry measure in integer bases

For a natural integer base the greedy transformation sends `1` to the fixed
point `0`. Hence only the index-zero term of the Parry measure formula remains.
These algebraic measure identities do not need the later normality hypothesis
`2 ≤ B`.
-/

noncomputable section

open MeasureTheory

namespace LambertDigits.Pisot.Geometry

@[simp]
theorem betaMap_zero (β : ℝ) : betaMap β 0 = 0 := by
  simp [betaMap]

@[simp]
theorem betaMap_natCast_one (B : ℕ) : betaMap (B : ℝ) 1 = 0 := by
  simp [betaMap]

@[simp]
theorem betaMap_natCast_iterate_one_succ (B n : ℕ) :
    (betaMap (B : ℝ))^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, betaMap_natCast_one]
  exact Function.iterate_fixed (betaMap_zero (B : ℝ)) n

@[simp]
theorem parryRawMeasure_natCast (B : ℕ) :
    parryRawMeasure (B : ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  ext s hs
  rw [parryRawMeasure, Measure.sum_apply _ hs]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

@[simp]
theorem parryMeasure_natCast (B : ℕ) :
    parryMeasure (B : ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  simp [parryMeasure, Measure.restrict_apply_univ]

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.parryRawMeasure_natCast
#print axioms LambertDigits.Pisot.Geometry.parryMeasure_natCast
