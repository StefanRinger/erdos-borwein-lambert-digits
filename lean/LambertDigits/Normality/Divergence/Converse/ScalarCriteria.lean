import LambertDigits.Pisot.Parry.Endpoints
import LambertDigits.Foundations.Canonical.Pisot_Geometry.IntegerTorus
import LambertDigits.Pisot.Geometry.Series

/-! Closed scalar criteria used in the active-prime converse.
The inherited normality predicates include the full sign and radix normalization. -/
noncomputable section
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: app:active-prime-converse (Section F.7), the closed full greedy criterion
from lem:mme (Lemma A.14(ii)) excludes scalar Pisot normality.
-/
theorem notBetaNormal_of_notHaar {β α : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hnot : ¬LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β α (LambertDigits.Pisot.Geometry.pisotDegree β))) :
    ¬LambertDigits.Pisot.Geometry.IsBetaNormal β α :=
  fun hnormal => hnot ((LambertDigits.Pisot.Parry.lemma_9_2_ii hβ α).mp hnormal)

/-- Paper: app:active-prime-converse (Section F.7), the full signed integer-base
normality criterion follows from the actual torus power orbit.
-/
theorem notNormal_of_notHaar (B : ℕ) (hB : 2 ≤ B) (α : ℝ)
    (hnot : ¬LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit (B : ℝ) α (LambertDigits.Pisot.Geometry.pisotDegree (B : ℝ)))) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B α := by
  intro hnormal
  exact hnot ((LambertDigits.Pisot.Geometry.haarGeneric_torusPowerOrbit_natCast_iff B hB α).mpr
    ((LambertDigits.Pisot.Geometry.isBetaNormal_natCast_iff B hB α).mpr hnormal))

/-- Paper: app:active-prime-converse (Section F.7), both scalar series have exactly the same positive indices.
-/
theorem seriesValue_eq_betaSeries (B : ℕ) (g : ℕ → ℤ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B g = LambertDigits.Pisot.Geometry.betaSeries (B : ℝ) g :=
  (LambertDigits.Pisot.Geometry.betaSeries_natCast B g).symm

#print axioms notBetaNormal_of_notHaar
#print axioms notNormal_of_notHaar
#print axioms seriesValue_eq_betaSeries

end LambertDigits.Normality.Divergence.Converse
