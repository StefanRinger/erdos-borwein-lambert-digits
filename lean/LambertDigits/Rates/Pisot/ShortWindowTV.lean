import LambertDigits.Rates.Pisot.ScalarWordRate

/-! # Genuine logarithmic-window total variation for the normalized Pisot series -/
noncomputable section
open Filter Real Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Pisot.Parry LambertDigits.Normality.Divergence LambertDigits.Probability LambertDigits.Averages
open LambertDigits.Rates.Arithmetic
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace LambertDigits.Rates.Pisot
variable {a : ℕ} {β : ℝ}

/-- The full total variation of every fixed logarithmic
cutoff is bounded for the actual normalized coefficient series. -/
theorem normalized_cutoff_tv_rate_nat (d : MStarDataDiv a) (hβ : IsPisot β)
    (hq : 2≤pisotDegree β) {K : ℝ} (hK : 0<K) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ Y : ℕ in atTop,∀hY:1≤(Y:ℝ),
      finiteTV
        (dyadicGreedyLaw β (normalizedValue β (betaSeries β d.coeff))
          (pisotWordCutoff K (nu d Y)) Y hY).mass
        (parryWordLaw hβ (pisotWordCutoff K (nu d Y))).mass≤
      C*pisotWordRate (nu d Y) := by
  let x:=normalizedValue β (betaSeries β d.coeff)
  have hx : x∈Ico (0:ℝ) 1 := normalizedValue_mem_Ico hβ.1 _
  obtain ⟨J,hJ,hgrid⟩:=exists_admissibleGrid (companionMatrix (minpoly ℤ β))
  obtain ⟨Dspec⟩:=(companion_isPisotMatrix hβ).exists_spectralData
  obtain ⟨CE,hCE,hentropy⟩:=normalized_near_scale_cube_entropy_rate d hβ hq J hJ hgrid
  let C₀:=max 2 CE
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
  refine ⟨Cbound,hCbound,?_⟩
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
  intro hYproof
  exact hTV

end LambertDigits.Rates.Pisot
#print axioms LambertDigits.Rates.Pisot.normalized_cutoff_tv_rate_nat
