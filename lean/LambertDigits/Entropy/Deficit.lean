import LambertDigits.Entropy.Assumptions
import LambertDigits.Pisot.Transfer.EntropyLimitingRateTorus
import LambertDigits.Pisot.Transfer.Assumptions

/-!
# A bounded block-entropy deficit vanishes through subadditivity

For invariant laws, the seemingly stronger deficit form is already
equivalent to the exact contract. This is a finite subadditivity adapter,
not a proof of the still separate uniqueness statement.
-/

noncomputable section
open MeasureTheory Filter

namespace LambertDigits.Entropy

/-- An error independent of block length cannot allow a positive linear
gap at one block length in a subadditive sequence. -/
theorem subadditive_lower_of_bounded_deficit (u : ℕ → ℝ) (hu : Subadditive u)
    (h C : ℝ) (hlower : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * h - C ≤ u n) :
    ∀ r : ℕ, 1 ≤ r → (r : ℝ) * h ≤ u r := by
  intro r hr
  by_contra hbad
  have hgap : 0 < (r : ℝ) * h - u r := sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (1 : ℝ) ((C + u 0) / ((r : ℝ) * h - u r)))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnpos : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn1)
  have hnr : 1 ≤ n * r := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.ne_of_gt hnpos) (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hr)))
  have hlo := hlower (n * r) hnr
  have hup := hu.apply_mul_add_le n r 0
  simp only [Nat.add_zero, Nat.cast_mul] at hlo hup
  have hlarge : C + u 0 < (n : ℝ) * ((r : ℝ) * h - u r) := by
    exact (div_lt_iff₀ hgap).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  nlinarith

/-- The already established pointwise subadditivity can be integrated. -/
theorem averagedCubeBlockEntropy_subadditive {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q)))) :
    Subadditive (LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν) := by
  intro r s
  exact (integral_mono (LambertDigits.Pisot.Transfer.integrable_cubeBlockEntropy A J hJ ν (r + s))
    ((LambertDigits.Pisot.Transfer.integrable_cubeBlockEntropy A J hJ ν r).add
      (LambertDigits.Pisot.Transfer.integrable_cubeBlockEntropy A J hJ ν s))
    (fun θ => LambertDigits.Pisot.Transfer.cubeBlockEntropy_subadditive A J hJ ν hν θ r s)).trans_eq
      (integral_add (LambertDigits.Pisot.Transfer.integrable_cubeBlockEntropy A J hJ ν r)
        (LambertDigits.Pisot.Transfer.integrable_cubeBlockEntropy A J hJ ν s))

/-- Uniqueness at full entropy already suffices with a bounded deficit. -/
theorem mme_flat_with_deficit_of_mme_flat (h : mmeFlat) : mmeFlatWithDeficit := by
  intro q A β hA J hJ ν hν hfull
  obtain ⟨C, hC⟩ := hfull
  apply h q A β hA J hJ ν hν
  intro r hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  apply (le_div_iff₀ hrpos).mpr
  simpa only [mul_comm] using subadditive_lower_of_bounded_deficit
    (LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ν)
    (averagedCubeBlockEntropy_subadditive A J hJ ν hν) (Real.logb 2 β) C hC r hr

/-- The original standard contract implies the narrower contract actually used.
The theorem compares inputs; it does not remove them. -/
theorem mme_flat_of_standard (h : LambertDigits.Pisot.Transfer.standardTorusMaximalEntropy) : mmeFlat := by
  intro q A β hA J hJ ν hν hfull
  obtain ⟨κ,hκ,hHaar,hrate⟩ := h q A β hA ν hν
  apply hHaar
  exact LambertDigits.Pisot.Transfer.invariant_cube_entropy_bound_eq A J hJ ν hν hfull hκ (hrate J hJ)

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.subadditive_lower_of_bounded_deficit
#print axioms LambertDigits.Entropy.averagedCubeBlockEntropy_subadditive
#print axioms LambertDigits.Entropy.mme_flat_with_deficit_of_mme_flat
#print axioms LambertDigits.Entropy.mme_flat_of_standard
