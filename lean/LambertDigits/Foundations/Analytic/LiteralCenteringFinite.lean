import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIFormulaA
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeTupleMass

/-!
# Absolute complex centering assembly

The centered part is an intermediate finite input here; the following
literal paper module discharges it from the proved SI centering theorem.
-/

noncomputable section
namespace LambertDigits.Foundations.Analytic

open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

/-- Paper: as:centering, the upper retained-mass bound is sufficient for the absolute complex assembly.
-/
lemma literalRetainedMassUpper {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (L η : ℝ) (hη : 0 < η) :
    totalPaddingBinMass (primeTupleDivisors P) Q L η ≤
      paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j) := by
  rw [totalPaddingBinMass_eq _ Q L η hη]
  calc
    _ ≤ ∑ d ∈ primeTupleDivisors P, paddingTiltNormalizer Q / (d : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [paddingPairHarmonicMass_probability Q hQ]
      have hb := mul_le_mul_of_nonneg_left
        ((reciprocalPaddingLaw Q).probability_le_one
          (fun b => PaddingPairEligible L η d (paddingSelectedDivisor Q b)))
        (div_nonneg (paddingTiltNormalizer_pos Q).le (Nat.cast_nonneg d))
      simpa only [mul_one] using hb
    _ = paddingTiltNormalizer Q *
        (∑ d ∈ primeTupleDivisors P, 1 / (d : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ = _ := by
      rw [primeTupleDivisors_mass P hprime hdisjoint]
      simp only [primeHarmonicMass_eq_sum]

/-- Paper: as:centering, finite absolute complex centering assembly before division by S₀.
-/
lemma absoluteCenteringAssembly {R M F : ℂ} {S₀ SV K E : ℝ}
    (hE : 0 ≤ E) (hmass : S₀ ≤ SV)
    (hcenter : ‖R - M‖ ≤ 101 * K * SV)
    (hfull : ‖M - (S₀ : ℂ) * F‖ ≤ S₀ * E) :
    ‖R - (S₀ : ℂ) * F‖ ≤ SV * (E + 101 * K) := by
  calc
    _ = ‖(R - M) + (M - (S₀ : ℂ) * F)‖ := by congr 1; ring
    _ ≤ ‖R - M‖ + ‖M - (S₀ : ℂ) * F‖ := norm_add_le _ _
    _ ≤ 101 * K * SV + S₀ * E := add_le_add hcenter hfull
    _ ≤ 101 * K * SV + SV * E :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hmass hE)
    _ = _ := by ring

/-- Paper: as:centering, finite absolute-difference assembly only.
This preserves the actual phased raw bins and the literal complex prefix.
The analytic centering estimate is an explicit input here, and therefore this
conditional adapter alone is not the completed optional Lemma.
-/
theorem literalWeightedCenteringFinite {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (L η x K : ℝ) (hL : 1 ≤ L) (hx : 0 < x) (hη : 0 < η)
    (f g : ℕ → ℂ) (hf : UnitBoundedMultiplicative f)
    (hg : UnitBoundedMultiplicative g)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ)
    (hunit : ∀ d ∈ primeTupleDivisors P,
      ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        IsUnit ((q * d : ℕ) : ZMod ℓ))
    (hflocal : ∀ d ∈ primeTupleDivisors P,
      ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        LocalUnitPowers f (q * d))
    (hglocal : ∀ d ∈ primeTupleDivisors P,
      ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        LocalUnitPowers g (q * d))
    (hcenter : ‖∑ j ∈ paddingBinIndices L η,
        phasedNonrawBin P (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
          actualPaddingCoefficient (numericalBinEligible L η j) f g ℓ b h
          (x * Real.exp ((j : ℝ) * η))‖ ≤
      101 * K * (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j))) :
    ‖(∑ j ∈ paddingBinIndices L η,
        phasedRawBin P (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
          (numericalBinEligible L η j) f g ℓ b h (x * Real.exp ((j : ℝ) * η))) -
      (totalPaddingBinMass (primeTupleDivisors P) Q L η : ℂ) *
        (positivePrefix (phasedBasePair f g ℓ b h) ⌊x⌋₊ / (x : ℂ))‖ ≤
      (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) *
        (2 * η + 1 / x + 101 * K) := by
  have hD : ∀ d ∈ primeTupleDivisors P, 0 < d := by
    intro d hd
    obtain ⟨y, _, rfl⟩ := mem_image.mp hd
    exact prod_pos fun j _ => (hprime j _ (y j).property).pos
  have hfull := phasedNumericalBins_error (primeTupleDivisors P) Q hD hQ L η x hL hx hη.le
    f g hf hg ℓ b h hunit hflocal hglocal
  apply absoluteCenteringAssembly (by positivity)
    (literalRetainedMassUpper P hprime hdisjoint Q hQ L η hη) _ hfull
  rw [phasedRawBins_sub_full P hprime hdisjoint]
  exact hcenter

#print axioms literalRetainedMassUpper
#print axioms absoluteCenteringAssembly
#print axioms literalWeightedCenteringFinite

end LambertDigits.Foundations.Analytic
