import LambertDigits.Applications.Natural.FirstClass
import LambertDigits.Normality.Divergence.ZeroEndpoints

/-! # The complete ordinary multiplicative main theorem -/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.Applications.Natural
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary LambertDigits.Resonance.Geometry.Converse

/-- Paper: thm:main-multiplicative (Main Theorem), the support and
one-sided zero-block conclusions use no correlation input.
-/
theorem ordinaryDependentZeroLaw {a B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : IsM a g) :
    Tendsto (supportProportion g) atTop (𝓝 (supportDensity g)) ∧
    0 < supportDensity g ∧ supportDensity g ≤ 1 ∧
    (¬MultiplicativelyIndependent a B →
      (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent B (seriesValue B g) L)) ∧
      (supportDensity g < Real.log (B : ℝ) →
        ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g)) ∧
      (3 ≤ B → ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g))) := by
  have hgdiv := LambertDigits.Normality.Divergence.isMStarDiv_of_isMStar hg.isMStar
  have ha : 2 ≤ a := by obtain ⟨d, _⟩ := hg; exact d.two_le_a
  refine ⟨LambertDigits.Normality.Divergence.supportProportion_tendsto_of_isMStar hgdiv,
    LambertDigits.Normality.Divergence.supportDensity_pos hgdiv, supportDensity_le_one g, ?_⟩
  intro hdep
  have hD : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ a ^ u = B ^ v := by
    by_contra hnone
    apply hdep
    intro u v hu hv heq
    exact hnone ⟨u, v, by omega, by omega, heq⟩
  obtain ⟨u, v, hu, hv, heq⟩ := hD
  obtain ⟨c, t, r, hc, ht, hr, haeq, hBeq⟩ :=
    LambertDigits.Normality.Divergence.commonPowerOfEqualPowers ha hB hu hv heq
  subst a
  subst B
  refine ⟨?_, LambertDigits.Normality.Divergence.notNormalOfSupport hc ht hr hgdiv,
    fun hthree => LambertDigits.Normality.Divergence.notNormalOfBaseThree hc ht hr hthree hgdiv⟩
  intro ε hε
  obtain ⟨Lε, hL⟩ := LambertDigits.Normality.Divergence.theoremZero_nat hc ht hr hgdiv hε
  exact ⟨Lε, fun L hLL => (hL L hLL).2 (fun n hn => hg.nonneg hn)⟩

/-- Paper: thm:main-multiplicative (Main Theorem), the dependent-base
phase-conditioned and unrestricted natural word laws, with the original
coefficient sequence identified at every positive integer.
-/
theorem ordinaryDependentWords (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : IsM a g)
    (hdep : ¬MultiplicativelyIndependent a B) :
    ∃ c r t : ℕ, 2 ≤ c ∧ 1 ≤ r ∧ 1 ≤ t ∧ a = c ^ t ∧ B = c ^ r ∧
      ∃ d : GeneralLocalData (c ^ t),
        (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
        LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d := by
  have ha : 2 ≤ a := by obtain ⟨d, _⟩ := hg; exact d.two_le_a
  have hD : ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ a ^ u = B ^ v := by
    by_contra hnone
    apply hdep
    intro u v hu hv heq
    exact hnone ⟨u, v, by omega, by omega, heq⟩
  obtain ⟨u, v, hu, hv, heq⟩ := hD
  obtain ⟨c, t, r, hc, ht, hr, haeq, hBeq⟩ :=
    LambertDigits.Normality.Divergence.commonPowerOfEqualPowers ha hB hu hv heq
  subst a
  subst B
  obtain ⟨d, hactive, hcoeff⟩ := ordinaryIsAllActive hg
  exact ⟨c, r, t, hc, hr, ht, rfl, rfl, generalDataOfAllActive d hactive,
    hcoeff, LambertDigits.Resonance.Natural.allActiveNatural_from_AS hAS hc hr ht d hactive⟩

/-- Paper: thm:main-multiplicative (Main Theorem), all assertions.
GeneralNaturalConclusion is the existing complete phase-conditioned and
unrestricted cylinder law, not merely existence of unspecified frequencies.
-/
theorem mainMultiplicative (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {a B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ} (hg : IsM a g) :
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g) ↔ MultiplicativelyIndependent a B) ∧
    Tendsto (supportProportion g) atTop (𝓝 (supportDensity g)) ∧
    0 < supportDensity g ∧ supportDensity g ≤ 1 ∧
    (¬MultiplicativelyIndependent a B →
      (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
        Real.exp (-(supportDensity g + ε) * (L : ℝ)) ≤
          lowerFrequency (oneSidedEvent B (seriesValue B g) L)) ∧
      (supportDensity g < Real.log (B : ℝ) →
        ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g)) ∧
      (3 ≤ B → ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (seriesValue B g)) ∧
      ∃ c r t : ℕ, 2 ≤ c ∧ 1 ≤ r ∧ 1 ≤ t ∧ a = c ^ t ∧ B = c ^ r ∧
        ∃ d : GeneralLocalData (c ^ t),
          (∀ n : ℕ, 0 < n → g n = d.coeff n) ∧
          LambertDigits.Certificates.GeneralNaturalConclusion (r := r) d) := by
  obtain ⟨hsupport, hpos, hle, hzero⟩ := ordinaryDependentZeroLaw hB hg
  refine ⟨ordinaryNormalIffIndependent hAS hB hg, hsupport, hpos, hle, ?_⟩
  intro hdep
  obtain ⟨hz, hδ, hthree⟩ := hzero hdep
  exact ⟨hz, hδ, hthree, ordinaryDependentWords hAS hB hg hdep⟩

end LambertDigits.Applications.Natural
#print axioms LambertDigits.Applications.Natural.ordinaryDependentZeroLaw
#print axioms LambertDigits.Applications.Natural.ordinaryDependentWords
#print axioms LambertDigits.Applications.Natural.mainMultiplicative
