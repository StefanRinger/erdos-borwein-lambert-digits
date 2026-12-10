import LambertDigits.Rates.Pisot.NormalizedSelectionRate
import LambertDigits.Rates.Pisot.NearbyWordRate
import LambertDigits.Rates.Pisot.NumericWordRate
import LambertDigits.Rates.Pisot.AllWordsRate
import LambertDigits.Rates.Pisot.RateTransfer
import LambertDigits.Pisot.Transfer.PisotFrameworkParameter

/-! # The complete corrected word rate for the actual normalized Pisot series -/
noncomputable section
open Filter Real Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}

/-- Optimized form: every individual
word of the actual normalized full coefficient series has the endpoint rate. -/
theorem uniform_normalized_pisot_word_rate_nat (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀r:ℕ,0<r→∀w:Fin r→ℕ,
      |wordFrequency (greedyDigit β (normalizedValue β (betaSeries β d.coeff))) r Y w-
        (parryMeasure β).real (greedyCylinder β r w)|≤C*pisotWordRate (nu d Y) := by
  let x:=normalizedValue β (betaSeries β d.coeff)
  have hx : x∈Ico (0:ℝ) 1 := normalizedValue_mem_Ico hβ.1 _
  obtain ⟨J,hJ,hgrid⟩:=exists_admissibleGrid (companionMatrix (minpoly ℤ β))
  obtain ⟨Dspec⟩:=(companion_isPisotMatrix hβ).exists_spectralData
  obtain ⟨CE,hCE,hentropy⟩:=normalized_near_scale_cube_entropy_rate d hβ hq J hJ hgrid
  let C₀:=max 2 CE
  let K:=1+1/log β
  have hlβ:=log_pos hβ.1
  have hK : 0<K := by dsimp [K]; positivity
  have hKlarge : 1≤K*log β := by dsimp only [K]; field_simp; linarith
  let Cmix:=parryMixingConstant hβ
  let θmix:=parryMixingRate hβ
  let A:=digitFiberRateConstant hβ (digitGridSize hβ Dspec J)
  let B:=max 0 (logb 2 (1/gibbsConstant hβ))
  have hCmix : 1≤Cmix := parryMixingConstant_ge_one hβ
  have hθmix:=parryMixingRate_bounds hβ
  have hA : 0≤A := digitFiberRateConstant_nonneg hβ _
  have hB : 0≤B := le_max_left _ _
  have hC₀ : 2≤C₀ := le_max_left _ _
  obtain ⟨Cbound,hCbound,hnum⟩:=numeric_pisot_word_rate d hCmix hθmix.1 hθmix.2 hK hC₀ hA hB
  refine ⟨Cbound+(parryWeightSum β).toReal,by positivity,?_⟩
  filter_upwards [hentropy,hnum,pisot_balance_scales_eventually d hCmix hθmix.1 hθmix.2 hK hC₀,
    (nu_tendsto d).eventually_ge_atTop (exp 1),eventually_ge_atTop (2:ℕ)]
    with Y hH hnumeric hscales hν hY
  let s:=pisotWordCutoff K (nu d Y)
  let g:=pisotMixingGap Cmix θmix (nu d Y)
  let Vbudget:=C₀*budgetWeight (nu d Y)
  let τ:=pisotBalance ((s+g:ℕ):ℝ) Vbudget
  have hs : 0<s := hscales.1
  have hτ : 0<τ := hscales.2.2.1
  have hτsmall : τ≤1/6 := hscales.2.2.2.1
  have hfit : 2*(s+g)≤ell d Y := hscales.2.2.2.2.1
  have hYell : 2*(ell d Y:ℝ)≤Y := hscales.2.2.2.2.2.1
  have hYτ : 2/τ≤Y := hscales.2.2.2.2.2.2
  obtain ⟨V,hV0,hV1,hHV⟩:=hH τ hτ hτsmall hYτ
  have hn1 : 1≤nu d Y := (one_le_exp (by norm_num : (0:ℝ)≤1)).trans hν
  have hw:=budgetWeight_nonneg hn1
  have hE : 0≤CE*budgetWeight (nu d Y) := mul_nonneg hCE.le hw
  have hEV : CE*budgetWeight (nu d Y)≤Vbudget :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hw
  have htv:=greedy_tv_from_near_entropy hβ Dspec hx (ell d Y) s g J hs hJ hfit
    hτ hτsmall hYτ hYell hV0 hV1 hE hHV
  have hbound:=hnumeric s le_rfl (CE*budgetWeight (nu d Y)) hE hEV
  have hY1 : 1≤(Y:ℝ) := by exact_mod_cast (show 1≤Y by omega)
  have hTV : finiteTV (dyadicGreedyLaw β x s Y hY1).mass (parryWordLaw hβ s).mass≤
      Cbound*pisotWordRate (nu d Y) := by
    apply htv.trans
    simpa only [s, g, τ, Vbudget, Cmix, θmix, A, B, Nat.cast_add] using hbound
  have hall:=all_greedy_words_of_cutoff_tv hβ hx hKlarge hν hY1
    (mul_nonneg hCbound.le (pisotWordRate_nonneg hn1)) hTV
  intro r hr w
  have hh:=hall r w
  change |wordFrequency (greedyDigit β x) r Y w-(parryMeasure β).real (greedyCylinder β r w)|≤_
  convert hh using 1 <;> ring

/-- The actual series has the corrected rate at every real scale and
ordinary prefix, uniformly over all positive word lengths. -/
theorem uniform_normalized_pisot_word_rate (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) :
    ∃ C : ℝ,0<C ∧
      (∀ᶠ Y:ℝ in atTop,∀r:ℕ,0<r→∀w:Fin r→ℕ,
        |wordFrequency (greedyDigit β (normalizedValue β (betaSeries β d.coeff))) r Y w-
          (parryMeasure β).real (greedyCylinder β r w)|≤C*pisotWordRate (activeNu d Y)) ∧
      (∀ᶠ N:ℕ in atTop,∀r:ℕ,0<r→∀w:Fin r→ℕ,
        |prefixWordFrequency (greedyDigit β (normalizedValue β (betaSeries β d.coeff))) r N w-
          (parryMeasure β).real (greedyCylinder β r w)|≤C*pisotWordRate (prefixNu d.P₀ N)+5/sqrt N) := by
  obtain ⟨C,hC,hbound⟩:=uniform_normalized_pisot_word_rate_nat d hβ hq
  have hh:=real_and_prefix_pisot_rate_of_nat
    (greedyDigit β (normalizedValue β (betaSeries β d.coeff)))
    (fun r w=>(parryMeasure β).real (greedyCylinder β r w))
    (parry_word_reference_bounds hβ) d.active_divergence hC hbound
  exact ⟨C+2,by linarith,hh.1,hh.2⟩

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.uniform_normalized_pisot_word_rate
