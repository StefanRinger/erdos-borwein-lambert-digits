import LambertDigits.Pisot.Rates.RawWordTransfer
import LambertDigits.Pisot.Rates.EffectiveNumeric
import LambertDigits.Pisot.Rates.EffectiveTransfer
import LambertDigits.Rates.Pisot.AllWordsRate

/-! # The explicit radix word rate from the actual entropy budget

`thm:rate-pisot`: every scalar threshold is a displayed term in
the finite Parry data, the sharp fiber constant and the supplied
arithmetic entropy budget. There is no selected asymptotic threshold.
-/

noncomputable section
open Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open LambertDigits.Rates LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
open scoped Classical
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {a : ℕ} {β : ℝ}

/-- The literal natural-scale discrepancy coefficient. -/
def effectiveRadixCoefficient (hβ : IsPisot β) (CE : ℝ) : ℝ :=
  5 * (pisotStepConstant (searchedMixingConstant hβ) (searchedMixingRate hβ)
    (1+1/log β) * max 2 CE) ^ (1/3 : ℝ) + 4 + (1-β⁻¹)⁻¹

/-- The literal active-mass threshold before real and prefix transfer. -/
def effectiveRadixMass (d : MStarDataDiv a) (hβ : IsPisot β) (J : ℕ)
    (CE entropyMass : ℝ) : ℝ :=
  pisotNaturalMassThreshold d (searchedMixingConstant hβ) (searchedMixingRate hβ)
    (1+1/log β) (max 2 CE) (radixEntropyConstant hβ J)
    (max 0 (logb 2 (1/gibbsConstant hβ))) entropyMass

theorem effectiveRadixCoefficient_pos (hβ : IsPisot β) (CE : ℝ) :
    0 < effectiveRadixCoefficient hβ CE := by
  have hl := log_pos hβ.1
  have hk : 0 < 1+1/log β := by positivity
  have hs := pisotStepConstant_pos (searchedMixingConstant_ge_one hβ)
    (searchedMixingRate_bounds hβ).1 (searchedMixingRate_bounds hβ).2 hk
  have hC : (0 : ℝ) < max 2 CE := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hinv : 0 < 1-β⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hβ.1)
  unfold effectiveRadixCoefficient
  positivity

/-- A finite raw-orbit entropy estimate gives every actual radix word
at every natural scale passing the explicit mass tests. -/
theorem radix_word_rate_of_entropy_mass (d : MStarDataDiv a) (hβ : IsPisot β)
    (α : ℝ) (J : ℕ) (hJ : 0 < J) {CE entropyMass : ℝ} (hCE : 0 < CE)
    (hnear : ∀ Y : ℕ, entropyMass ≤ lambda d Y →
      ∀ theta : ℝ, 0 < theta → theta ≤ 1/6 → 2/theta ≤ (Y : ℝ) →
        ∃ V : ℝ, (Y : ℝ) ≤ V ∧ V ≤ (1+theta)*(Y : ℝ) ∧
          (ell d Y : ℝ)*logb 2 β - 3*(ell d Y : ℝ)*(CE*budgetWeight (nu d Y))/theta ≤
            averagedCubeBlockEntropy (companionMatrix (minpoly ℤ β)) J hJ
              (dyadicOrbitLaw (torusPowerOrbit β α (pisotDegree β)) V) (ell d Y))
    (Y : ℕ) (hmass : effectiveRadixMass d hβ J CE entropyMass ≤ lambda d Y)
    (r : ℕ) (w : Fin r → ℕ) :
    |wordFrequency (radixDigit β α) r Y w -
      (parryMeasure β).real (greedyCylinder β r w)| ≤
        effectiveRadixCoefficient hβ CE * pisotWordRate (nu d Y) := by
  let C₀ := max 2 CE
  let K := 1+1/log β
  let Cmix := searchedMixingConstant hβ
  let θmix := searchedMixingRate hβ
  let A := radixEntropyConstant hβ J
  let B := max 0 (logb 2 (1/gibbsConstant hβ))
  have hlβ := log_pos hβ.1
  have hK : 0 < K := by dsimp [K]; positivity
  have hKlarge : 1 ≤ K*log β := by dsimp [K]; field_simp; linarith
  have hCmix : 1 ≤ Cmix := searchedMixingConstant_ge_one hβ
  have hθmix := searchedMixingRate_bounds hβ
  have hA : 0 ≤ A := radixEntropyConstant_nonneg hβ J
  have hB : 0 ≤ B := le_max_left _ _
  have hC₀ : 2 ≤ C₀ := le_max_left _ _
  have hm : pisotNaturalMassThreshold d Cmix θmix K C₀ A B entropyMass ≤ lambda d Y := hmass
  have hnumeric := numeric_pisot_word_rate_of_mass d hCmix hθmix.1 hθmix.2 hK hC₀ hA hB
    entropyMass Y hm
  have hscales := pisot_balance_scales_of_mass d hCmix hθmix.1 hθmix.2 hK hC₀
    A B entropyMass Y hm
  have hν : exp 1 ≤ nu d Y := (le_max_left _ _).trans
    (nu_ge_pisotWordThreshold d Cmix θmix K C₀ A B entropyMass Y hm)
  let s := pisotWordCutoff K (nu d Y)
  let g := pisotMixingGap Cmix θmix (nu d Y)
  let Vbudget := C₀*budgetWeight (nu d Y)
  let τ := pisotBalance ((s+g : ℕ) : ℝ) Vbudget
  have hs : 0 < s := hscales.1
  have hτ : 0 < τ := hscales.2.2.1
  have hτsmall : τ ≤ 1/6 := hscales.2.2.2.1
  have hfit : 2*(s+g) ≤ ell d Y := hscales.2.2.2.2.1
  have hYell : 2*(ell d Y : ℝ) ≤ Y := hscales.2.2.2.2.2.1
  have hYτ : 2/τ ≤ Y := hscales.2.2.2.2.2.2
  have hbase : entropyMass ≤ lambda d Y := (le_max_left _ _).trans hm
  obtain ⟨V,hV0,hV1,hHV⟩ := hnear Y hbase τ hτ hτsmall hYτ
  have hn1 : 1 ≤ nu d Y := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hν
  have hw := budgetWeight_nonneg hn1
  have hE : 0 ≤ CE*budgetWeight (nu d Y) := mul_nonneg hCE.le hw
  have hEV : CE*budgetWeight (nu d Y) ≤ Vbudget :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hw
  have htv := raw_radix_tv_from_near_entropy hβ α (ell d Y) s g J hs hJ hfit
    hτ hτsmall hYτ hYell hV0 hV1 hE hHV
  have hbound := hnumeric s le_rfl (CE*budgetWeight (nu d Y)) hE hEV
  have hY1 : 1 ≤ (Y : ℝ) := by
    have hh := rate_scale_two_le hτ (by linarith) hYτ
    linarith
  let Cbound := 5 * (pisotStepConstant Cmix θmix K * C₀) ^ (1/3 : ℝ) + 4
  have hCbound : 0 < Cbound := by
    have hh := pisotStepConstant_pos hCmix hθmix.1 hθmix.2 hK
    have hC : 0 < C₀ := by linarith
    dsimp [Cbound]
    positivity
  have hTV : finiteTV (dyadicGreedyLaw β (radixValue β α) s Y hY1).mass
      (parryWordLaw hβ s).mass ≤ Cbound*pisotWordRate (nu d Y) := by
    apply htv.trans
    simpa only [s, g, τ, Vbudget, Cmix, θmix, A, B, Cbound, Nat.cast_add] using hbound
  have hall := all_greedy_words_of_cutoff_tv hβ (radixValue_mem_Ico hβ.1 α)
    hKlarge hν hY1 (mul_nonneg hCbound.le (pisotWordRate_nonneg hn1)) hTV
  have hh := hall r w
  have he : greedyDigit β (radixValue β α) = radixDigit β α :=
    funext (greedyDigit_radixValue β α)
  rw [he] at hh
  rw [parryWeightSum_toReal hβ.1] at hh
  convert hh using 1 <;> unfold effectiveRadixCoefficient Cbound Cmix θmix K C₀ <;> ring

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.effectiveRadixCoefficient_pos
#print axioms LambertDigits.Pisot.Rates.radix_word_rate_of_entropy_mass
