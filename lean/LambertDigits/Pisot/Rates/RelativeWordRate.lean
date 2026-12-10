import LambertDigits.Pisot.Rates.EffectiveWordRate

/-! # The common explicit Pisot word scale

`thm:rate-pisot`: the natural, real and prefix estimates share
a literal scale built from the supplied active-mass crossing. The
same scale works for every permitted normalizing exponent.
-/

noncomputable section
open Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
variable {a : ℕ} {β : ℝ}

/-- The literal common reading scale, including real rounding and the
one-unit prefix mass reserve. -/
def effectiveRadixScale (d : MStarDataDiv a) (hβ : IsPisot β) (J : ℕ)
    (CE entropyMass : ℝ) (crossing : ℝ → ℝ) : ℝ :=
  relativeScaleThreshold crossing
    (pisotPrefixMassThreshold (pisotRealMassThreshold (effectiveRadixMass d hβ J CE entropyMass)))

theorem effectiveRadixScale_ge_three (d : MStarDataDiv a) (hβ : IsPisot β)
    (J : ℕ) (CE entropyMass : ℝ) (crossing : ℝ → ℝ) :
    3 ≤ effectiveRadixScale d hβ J CE entropyMass crossing := le_max_left _ _

/-- The explicit entropy budget and supplied mass crossing give the
full real-scale and prefix rate with a common constant and scale. -/
theorem relative_radix_word_rate_of_entropy (d : MStarDataDiv a) (hβ : IsPisot β)
    (α : ℝ) (J : ℕ) (hJ : 0 < J) {CE entropyMass : ℝ} (hCE : 0 < CE)
    (hnear : ∀ Y : ℕ, entropyMass ≤ lambda d Y →
      ∀ theta : ℝ, 0 < theta → theta ≤ 1/6 → 2/theta ≤ (Y : ℝ) →
        ∃ V : ℝ, (Y : ℝ) ≤ V ∧ V ≤ (1+theta)*(Y : ℝ) ∧
          (ell d Y : ℝ)*logb 2 β - 3*(ell d Y : ℝ)*(CE*budgetWeight (nu d Y))/theta ≤
            averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
              (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) V) (ell d Y))
    {crossing : ℝ → ℝ} (hcrossing : IsMassCrossing d.P₀ crossing) :
    let C := effectiveRadixCoefficient hβ CE + 2
    let Y₀ := effectiveRadixScale d hβ J CE entropyMass crossing
    0 < C ∧ 3 ≤ Y₀ ∧
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (radixDigit β α) r Y w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass d.P₀ Y))) ∧
      (∀ N : ℕ, Y₀^2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (radixDigit β α) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (prefixNu d.P₀ N) + 5/sqrt N) := by
  have hC := effectiveRadixCoefficient_pos hβ CE
  have hnat : ∀ n : ℕ, effectiveRadixMass d hβ J CE entropyMass ≤
      LambertDigits.Normality.Divergence.activeMass d.P₀ n → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
      |wordFrequency (radixDigit β α) r n w -
        (parryMeasure β).real (greedyCylinder β r w)| ≤
        effectiveRadixCoefficient hβ CE * pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass d.P₀ n)) := by
    intro n hn r hr w
    exact radix_word_rate_of_entropy_mass d hβ α J hJ hCE hnear n hn r w
  have hreal := real_pisot_word_rate_of_mass (radixDigit β α)
    (fun r w => (parryMeasure β).real (greedyCylinder β r w)) d.P₀
    (effectiveRadixCoefficient hβ CE) (effectiveRadixMass d hβ J CE entropyMass) hnat
  have hh := pisot_word_rate_of_relative_crossing (radixDigit β α)
    (fun r w => (parryMeasure β).real (greedyCylinder β r w))
    (parry_word_reference_bounds hβ) d.P₀
    (by linarith : 0 ≤ effectiveRadixCoefficient hβ CE + 2) hreal hcrossing
  exact ⟨by linarith, effectiveRadixScale_ge_three d hβ J CE entropyMass crossing, hh⟩

/-- Every allowed radix normalization has exactly the same common
constant and threshold, including all boundary conventions. -/
theorem relative_normalized_word_rate_of_entropy (d : MStarDataDiv a) (hβ : IsPisot β)
    (α : ℝ) (J : ℕ) (hJ : 0 < J) {CE entropyMass : ℝ} (hCE : 0 < CE)
    (hnear : ∀ Y : ℕ, entropyMass ≤ lambda d Y →
      ∀ theta : ℝ, 0 < theta → theta ≤ 1/6 → 2/theta ≤ (Y : ℝ) →
        ∃ V : ℝ, (Y : ℝ) ≤ V ∧ V ≤ (1+theta)*(Y : ℝ) ∧
          (ell d Y : ℝ)*logb 2 β - 3*(ell d Y : ℝ)*(CE*budgetWeight (nu d Y))/theta ≤
            averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
              (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) V) (ell d Y))
    {crossing : ℝ → ℝ} (hcrossing : IsMassCrossing d.P₀ crossing) :
    let C := effectiveRadixCoefficient hβ CE + 2
    let Y₀ := effectiveRadixScale d hβ J CE entropyMass crossing
    0 < C ∧ 3 ≤ Y₀ ∧ ∀ M : ℕ, |α| < β^M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|α|/β^M) (n+M)) r Y w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (LambertDigits.Normality.Divergence.activeMass d.P₀ Y))) ∧
      (∀ N : ℕ, Y₀^2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|α|/β^M) (n+M)) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (prefixNu d.P₀ N) + 5/sqrt N) := by
  obtain ⟨hC,hY,hdyadic,hprefix⟩ :=
    relative_radix_word_rate_of_entropy d hβ α J hJ hCE hnear hcrossing
  refine ⟨hC,hY,?_⟩
  intro M hM
  have he : (fun n => greedyDigit β (|α|/β^M) (n+M)) = radixDigit β α :=
    funext (fun n => (radixDigit_eq_of_normalizing_power hβ.1 M hM n).symm)
  rw [he]
  exact ⟨hdyadic,hprefix⟩

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.effectiveRadixScale_ge_three
#print axioms LambertDigits.Pisot.Rates.relative_radix_word_rate_of_entropy
#print axioms LambertDigits.Pisot.Rates.relative_normalized_word_rate_of_entropy
