import LambertDigits.Rates.Pisot.EmpiricalWords
import LambertDigits.Rates.Parry.VariationProjection

/-! Prefix projections and exponential atom bounds for the actual Parry word laws. -/
noncomputable section
open Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Probability LambertDigits.Averages LambertDigits.Rates.Parry
open scoped Classical ENNReal
namespace LambertDigits.Rates.Pisot
variable {β x : ℝ}

/-- Actual Parry cylinder masses have a uniform exponential upper bound. -/
theorem parry_greedyCylinder_mass_upper (hβ : 1<β) (r : ℕ) (w : Fin r→ℕ) :
    (parryMeasure β).real (greedyCylinder β r w)≤(parryWeightSum β).toReal/β^r := by
  have hβ0 : 0<β:=lt_trans zero_lt_one hβ
  have hm := Measure.le_iff'.mp (parryMeasure_le_weightSum β) (greedyCylinder β r w)
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_greedyCylinder β r w),
    Set.inter_eq_left.mpr (fun z hz=>hz.1)] at hm
  have hh:=hm.trans (mul_le_mul' le_rfl (volume_greedyCylinder_le hβ0 r w))
  have hf : parryWeightSum β * ENNReal.ofReal ((β^r)⁻¹)≠⊤ :=
    ENNReal.mul_ne_top (parryWeightSum_lt_top hβ).ne ENNReal.ofReal_ne_top
  have hr:=ENNReal.toReal_mono hf hh
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (inv_nonneg.mpr (pow_nonneg hβ0.le r)),div_eq_mul_inv] using hr

theorem parryWordLaw_max_atom (hβ : IsPisot β) (r : ℕ) (w : FiniteGreedyWord β r) :
    (parryWordLaw hβ r).mass w≤(parryWeightSum β).toReal/β^r := by
  rw [parryWordLaw_mass]
  exact parry_greedyCylinder_mass_upper hβ.1 r _

/-- The literal initial coordinates of a finite greedy word. -/
def finiteWordPrefix {r k : ℕ} (hk : k≤r) (w : FiniteGreedyWord β r) : FiniteGreedyWord β k :=
  fun i=>w (i.castLE hk)

theorem finiteWordPrefix_actual {r k : ℕ} (hk : k≤r) (m : ℕ) :
    finiteWordPrefix hk (finiteGreedyWord β r m x)=finiteGreedyWord β k m x := rfl

theorem image_dyadicGreedyLaw_prefix {r k : ℕ} (hk : k≤r) (Y : ℝ) (hY : 1≤Y)
    (w : FiniteGreedyWord β k) :
    (imageLaw (dyadicGreedyLaw β x r Y hY) (finiteWordPrefix hk)).mass w=
      (dyadicGreedyLaw β x k Y hY).mass w := by
  rw [dyadicGreedyLaw,image_sampleLaw]
  simp only [finiteWordPrefix_actual]
  rfl

theorem image_parryWordLaw_prefix (hβ : IsPisot β) {r k : ℕ} (hk : k≤r)
    (w : FiniteGreedyWord β k) :
    (imageLaw (parryWordLaw hβ r) (finiteWordPrefix hk)).mass w=(parryWordLaw hβ k).mass w := by
  letI : IsProbabilityMeasure (parryMeasure β):=parryMeasure_isProbabilityMeasure hβ.1
  rw [parryWordLaw,image_finiteObservationLaw]
  simp only [finiteWordPrefix_actual]
  rfl

theorem dyadicGreedyLaw_atom_le_prefix {r k : ℕ} (hk : k≤r) (Y : ℝ) (hY : 1≤Y)
    (w : FiniteGreedyWord β r) :
    (dyadicGreedyLaw β x r Y hY).mass w≤
      (dyadicGreedyLaw β x k Y hY).mass (finiteWordPrefix hk w) := by
  rw [←image_dyadicGreedyLaw_prefix hk Y hY]
  exact weight_le_image_weight (dyadicGreedyLaw β x r Y hY).nonneg (finiteWordPrefix hk) w

theorem parryWordLaw_atom_le_prefix (hβ : IsPisot β) {r k : ℕ} (hk : k≤r)
    (w : FiniteGreedyWord β r) :
    (parryWordLaw hβ r).mass w≤(parryWordLaw hβ k).mass (finiteWordPrefix hk w) := by
  rw [←image_parryWordLaw_prefix hβ hk]
  exact weight_le_image_weight (parryWordLaw hβ r).nonneg (finiteWordPrefix hk) w

theorem greedy_prefix_tv_le (hβ : IsPisot β) {r k : ℕ} (hk : k≤r) (Y : ℝ) (hY : 1≤Y) :
    finiteTV (dyadicGreedyLaw β x k Y hY).mass (parryWordLaw hβ k).mass≤
      finiteTV (dyadicGreedyLaw β x r Y hY).mass (parryWordLaw hβ r).mass := by
  have hp:=funext (image_dyadicGreedyLaw_prefix (β:=β) (x:=x) hk Y hY)
  have hq:=funext (image_parryWordLaw_prefix hβ hk)
  rw [←hp,←hq]
  exact finiteTV_image_le _ _ _

/-- Long individual words are controlled by any shorter genuine prefix
law and the exponentially small reference prefix atom. -/
theorem long_word_discrepancy_le_prefix_tv (hβ : IsPisot β) {r k : ℕ} (hk : k≤r)
    (Y : ℝ) (hY : 1≤Y) (w : FiniteGreedyWord β r) :
    |(dyadicGreedyLaw β x r Y hY).mass w-(parryWordLaw hβ r).mass w|≤
      finiteTV (dyadicGreedyLaw β x k Y hY).mass (parryWordLaw hβ k).mass+
        (parryWeightSum β).toReal/β^k := by
  have hp:=dyadicGreedyLaw_atom_le_prefix (x:=x) hk Y hY w
  have hq:=parryWordLaw_atom_le_prefix hβ hk w
  have hb:=parryWordLaw_max_atom hβ k (finiteWordPrefix hk w)
  have ht:=abs_atom_le_finiteTV (dyadicGreedyLaw β x k Y hY)
    (parryWordLaw hβ k) (finiteWordPrefix hk w)
  have htv : 0≤finiteTV (dyadicGreedyLaw β x k Y hY).mass (parryWordLaw hβ k).mass := by
    unfold finiteTV finiteL1
    positivity
  apply abs_le.mpr
  constructor
  · linarith [(dyadicGreedyLaw β x r Y hY).nonneg w]
  · linarith [(le_abs_self ((dyadicGreedyLaw β x k Y hY).mass (finiteWordPrefix hk w)-
      (parryWordLaw hβ k).mass (finiteWordPrefix hk w))).trans ht,
      (parryWordLaw hβ r).nonneg w]

#print axioms long_word_discrepancy_le_prefix_tv
end LambertDigits.Rates.Pisot
