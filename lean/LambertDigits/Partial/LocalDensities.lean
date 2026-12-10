import LambertDigits.Partial.MarkMoments
import LambertDigits.Binary.PureAggregation

/-! # The complete density and moment interface for the actual partial data -/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: lem:res-local-densities (Lemma 3.2), the original exact
nonzero marks have no mass outside the unit classes. -/
theorem partialMarkDensityZeroOfNotCoprime (r : ℕ) (u φ : ℤ)
    (hu : u ≠ 0) (hcop : ¬ Nat.Coprime u.natAbs c) :
    d.markDensity r u φ = 0 := by
  rw [← d.fully_active_mark_density]
  exact LambertDigits.Binary.pureMarkDensity_eq_zero_of_not_coprime d.fullyActiveData
    d.two_le_c r (d.markPhasePeriod_pos r) u φ hu hcop

/-- Paper: lem:res-local-densities (Lemma 3.2), the literal displayed
sum over nonzero coprime marks in a fixed residue class. -/
theorem partialClassDensityAggregateUnits (r R γ φ : ℕ) (hφ : φ < t) :
    d.classDensity r R γ φ =
      ∑' u : ℤ, if u ≠ 0 ∧ Nat.Coprime u.natAbs c ∧
          u % ((c ^ r) ^ R : ℕ) = (γ : ℤ) then
        d.markDensity r u (φ : ℤ) else 0 := by
  rw [d.classDensity_aggregate_marks r R γ φ hφ]
  apply tsum_congr
  intro u
  by_cases hu : u = 0
  · subst u
    simp
  by_cases hc : Nat.Coprime u.natAbs c
  · by_cases hg : u % ((c ^ r) ^ R : ℕ) = (γ : ℤ)
    · rw [if_pos ⟨hu, hg⟩, if_pos ⟨hu, hc, hg⟩]
    · rw [if_neg (fun h => hg h.2), if_neg (fun h => hg h.2.2)]
  · simp only [hc, false_and, and_false,
      partialMarkDensityZeroOfNotCoprime d r u φ hu hc, ite_self]

/-- Paper: lem:res-local-densities (Lemma 3.2), finite residue-mark
classes have their actual natural density. -/
alias partialClassDensityNatural := LambertDigits.NumberFields.Galois.PartiallyActiveData.classProportion_tendsto

/-- Paper: lem:res-local-densities (Lemma 3.2), extended without any
correlation input by thm:res-partial (Theorem 3.19(i)). The complete
original exact-density, residue-density, mass, positivity, first-moment
and every-real-prefix conclusions are retained.
-/
theorem partialLocalDensities (r : ℕ) :
    (∀ u φ : ℤ,
      Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => d.unitMark n = u ∧
        ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ % t)) atTop
        (𝓝 (d.markDensity r u φ))) ∧
    (∀ R γ φ : ℕ,
      Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => d.residueMarkPredicate r R γ φ (d.literalMarkLabel r n))) atTop
        (𝓝 (d.classDensity r R γ φ))) ∧
    (∀ R γ φ : ℕ, φ < t →
      d.classDensity r R γ φ =
        ∑' u : ℤ, if u ≠ 0 ∧ Nat.Coprime u.natAbs c ∧
            u % ((c ^ r) ^ R : ℕ) = (γ : ℤ) then
          d.markDensity r u (φ : ℤ) else 0) ∧
    (d.supportDensity = ∑ φ ∈ range t,
      ∑' u : ℤ, if u ≠ 0 then d.markDensity r u (φ : ℤ) else 0) ∧
    0 < d.supportDensity ∧
    Summable (fun z : Fin t × ℤ => |(z.2 : ℝ)| * d.markDensity r z.2 (z.1.val : ℤ)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.unitMark n : ℝ)|) ≤ C * x) := by
  exact ⟨d.markProportion_tendsto r, d.classProportion_tendsto r,
    partialClassDensityAggregateUnits d r, partialTotalMarkMass d r,
    partialSupportDensityPositive d, partialMarkFirstMoment d r,
    partialUnitMarkRealPrefix d⟩

end LambertDigits.Partial
#print axioms LambertDigits.Partial.partialMarkDensityZeroOfNotCoprime
#print axioms LambertDigits.Partial.partialClassDensityAggregateUnits
#print axioms LambertDigits.Partial.partialClassDensityNatural
#print axioms LambertDigits.Partial.partialLocalDensities
