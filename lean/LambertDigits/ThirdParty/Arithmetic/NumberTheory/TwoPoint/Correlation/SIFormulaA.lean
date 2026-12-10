/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIPhasedCentering
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedRawBin
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedFullTerm

/-! # Finite form of formula A

K denotes the explicit factor
CR*(1+B₀)*ℓ*(2h+1)*2^J*η⁻¹*L^(-1/20). The bound S*V/2≤S₀ gives the factor 202.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

lemma si_formulaA {F R M : ℂ} {S₀ SV K E : ℝ}
    (hS₀ : 0 < S₀) (hK : 0 ≤ K) (hmass : SV / 2 ≤ S₀)
    (hcenter : ‖R - M‖ ≤ 101 * K * SV)
    (hfull : ‖M - (S₀ : ℂ) * F‖ ≤ S₀ * E) :
    ‖F‖ ≤ ‖R‖ / S₀ + E + 202 * K := by
  have hm : SV ≤ 2 * S₀ := by linarith
  have hcenter' : ‖R - M‖ ≤ 202 * K * S₀ := by
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 101 * K by positivity)
    nlinarith only [hcenter, hh]
  have hn : ‖(S₀ : ℂ) * F‖ ≤ ‖R‖ + ‖R - M‖ + ‖M - (S₀ : ℂ) * F‖ := by
    calc
      _ = ‖(R - (R - M)) - (M - (S₀ : ℂ) * F)‖ := by congr 1; ring
      _ ≤ ‖R - (R - M)‖ + ‖M - (S₀ : ℂ) * F‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) (le_refl _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS₀.le] at hn
  calc
    ‖F‖ ≤ (‖R‖ + S₀ * E + 202 * K * S₀) / S₀ := by
      apply (le_div_iff₀ hS₀).mpr
      nlinarith only [hn, hcenter', hfull]
    _ = _ := by field_simp [hS₀.ne']

lemma phasedRawBin_sub_numericalBin {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (L η : ℝ) (j : ℤ) (f g : ℕ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) (T : ℝ) :
    phasedRawBin P R (numericalBinEligible L η j) f g ℓ b h T -
      phasedNumericalBin (primeTupleDivisors P) R L η j f g ℓ b h T =
      phasedNonrawBin P R actualPaddingCoefficient (numericalBinEligible L η j)
        f g ℓ b h T := by
  rw [phasedNumericalBin_tuple P hprime hdisjoint]
  unfold phasedRawBin phasedNonrawBin
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  ring

lemma phasedRawBins_sub_full {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (L η x : ℝ) (f g : ℕ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) :
    (∑ j ∈ paddingBinIndices L η,
      phasedRawBin P R (numericalBinEligible L η j) f g ℓ b h
        (x * Real.exp ((j : ℝ) * η))) -
      (∑ j ∈ paddingBinIndices L η,
        phasedNumericalBin (primeTupleDivisors P) R L η j f g ℓ b h
          (x * Real.exp ((j : ℝ) * η))) =
      ∑ j ∈ paddingBinIndices L η,
        phasedNonrawBin P R actualPaddingCoefficient (numericalBinEligible L η j)
          f g ℓ b h (x * Real.exp ((j : ℝ) * η)) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  exact phasedRawBin_sub_numericalBin P hprime hdisjoint R L η j f g ℓ b h _

/-- Positive padding mass of the actual truncated divisors. -/
lemma si_bounded_padding_mass_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (k : ℕ) :
    (∑ q ∈ boundedPaddingDivisors Q k, actualPaddingCoefficient q / (q : ℝ)) ≤
      paddingTiltNormalizer Q := by
  rw [paddingTiltNormalizer_eq_divisor_sum Q hQ]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by
    unfold actualPaddingCoefficient
    positivity)

/-- Formula A for the actual full and raw numerical bins.
The input K is supplied explicitly by si_phased_centering_bins. -/
theorem si_phased_formulaA {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (L η x K : ℝ) (hL : 1 ≤ L) (hx : 0 < x) (hη : 0 ≤ η) (hK : 0 ≤ K)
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
    (hS₀ : 0 < totalPaddingBinMass (primeTupleDivisors P) Q L η)
    (hmass : (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) / 2 ≤
      totalPaddingBinMass (primeTupleDivisors P) Q L η)
    (hcenter : ‖∑ j ∈ paddingBinIndices L η,
        phasedNonrawBin P (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
          actualPaddingCoefficient (numericalBinEligible L η j) f g ℓ b h
          (x * Real.exp ((j : ℝ) * η))‖ ≤
      101 * K * (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j))) :
    ‖positivePrefix (phasedBasePair f g ℓ b h) ⌊x⌋₊ / (x : ℂ)‖ ≤
      ‖∑ j ∈ paddingBinIndices L η,
        phasedRawBin P (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
          (numericalBinEligible L η j) f g ℓ b h (x * Real.exp ((j : ℝ) * η))‖ /
        totalPaddingBinMass (primeTupleDivisors P) Q L η +
      (2 * η + 1 / x) + 202 * K := by
  have hD : ∀ d ∈ primeTupleDivisors P, 0 < d := by
    intro d hd
    obtain ⟨y, _, rfl⟩ := mem_image.mp hd
    exact prod_pos fun j _ => (hprime j _ (y j).property).pos
  have hfull := phasedNumericalBins_error (primeTupleDivisors P) Q hD hQ L η x hL hx hη
    f g hf hg ℓ b h hunit hflocal hglocal
  have hcenter' :
      ‖(∑ j ∈ paddingBinIndices L η,
        phasedRawBin P (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
          (numericalBinEligible L η j) f g ℓ b h (x * Real.exp ((j : ℝ) * η))) -
        (∑ j ∈ paddingBinIndices L η,
          phasedNumericalBin (primeTupleDivisors P)
            (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊) L η j f g ℓ b h
            (x * Real.exp ((j : ℝ) * η)))‖ ≤
        101 * K * (paddingTiltNormalizer Q * ∏ j, primeHarmonicMass (P j)) := by
    rw [phasedRawBins_sub_full P hprime hdisjoint]
    exact hcenter
  exact si_formulaA hS₀ hK hmass hcenter' hfull

end LambertDigits.Correlation.Construction
