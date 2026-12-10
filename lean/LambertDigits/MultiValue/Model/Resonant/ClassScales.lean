import LambertDigits.MultiValue.Model.Resonant.WindowGeometry
import LambertDigits.MultiValue.Model.Resonant.ResidueAverages
import LambertDigits.Normality.Divergence.ZeroClassScales

/-! # Good residue classes for the weighted resonant prime model -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence

/-- the maximum actual atom with its fixed class-count factor.
-/
def atomEnvelope {c r : ℕ} (d : Data c r) (t : ℕ) (ε : ℝ) (L N : ℕ) : ℝ :=
  (((t * (L + Parameter.padding (c ^ t) ε) : ℕ) : ℝ) +
      (r : ℝ) * Parameter.buffer ε t r L + (activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ)) *
    (2 * Real.sqrt (d.rank : ℝ)) / Real.sqrt (activeMass d.P₀ (N : ℝ))

/-- actual weighted good classes at every resonant scale.
-/
theorem atomEnvelope_tendsto_zero {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε : ℝ) (L : ℕ) :
    Tendsto (atomEnvelope d t ε L) atTop (𝓝 0) := by
  let C : ℝ := ((t * (L + Parameter.padding (c ^ t) ε) : ℕ) : ℝ) +
    (r : ℝ) * Parameter.buffer ε t r L
  have h := (LambertDigits.Resonance.Geometry.quarter_atom_envelope_tendsto_zero
    (κ := 1) (show (0 : ℝ) < 1 by norm_num) C).div_const 3
  simp only [zero_div] at h
  have hlim := (h.const_mul (Real.sqrt (d.rank : ℝ))).comp
    ((activeMass_tendsto_atTop d.source.active_divergence).comp tendsto_natCast_atTop_atTop)
  simp only [mul_zero] at hlim
  convert hlim using 1
  funext N
  simp only [Function.comp_apply, atomEnvelope, one_mul, C]
  ring

/-- actual weighted good classes at every resonant scale.
-/
theorem modelHit_le_atomEnvelope_eventually {c r t : ℕ}
    (d : Data c r) (hr : 1 ≤ r) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ atomEnvelope d t ε L N ∧
      ∀ s ∈ (paperWindow d t ε η L N).goodResidues d t
          (Parameter.order L) (Parameter.delta ε) ((activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ)),
        ∀ j ∈ Ioc 0 (paperWindow d t ε η L N).S,
          (paperWindow d t ε η L N).modelHit d t s j ≤ atomEnvelope d t ε L N := by
  filter_upwards [literal_weighted_atom_eventually d t ε η hL,
    ((activeMass_tendsto_atTop d.source.active_divergence).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0] with N hatom hscale
  have hnonneg : 0 ≤ atomEnvelope d t ε L N := by
    unfold atomEnvelope
    positivity
  refine ⟨hnonneg, ?_⟩
  intro s hs j hj
  have hh := (paperWindow d t ε η L N).modelHit_le_on_goodResidues d
    t (Parameter.order L) s j (Parameter.delta ε) ((activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ))
    ((2 * Real.sqrt (d.rank : ℝ)) / Real.sqrt (activeMass d.P₀ (N : ℝ))) (by omega) (by positivity)
    (fun κ _ => hatom κ) hs hj
  convert hh using 1 <;>
    simp only [paperWindow, ZeroWindow.width, atomEnvelope] <;> ring

/-- actual weighted good classes at every resonant scale.
-/
theorem paperWindow_meanBound_tendsto {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε η : ℝ) (L : ℕ) :
    Tendsto (fun N : ℕ => (paperWindow d t ε η L N).meanBound d t) atTop
      (𝓝 (Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff) (heightBudget d) t r L)) := by
  have h := ((truncatedSupportDensity_tendsto d.model).comp (zeroSmallCutoff_tendsto d.source.active_divergence)).mul_const
    (((L + Parameter.padding (c ^ t) ε : ℕ) : ℝ) + (r : ℝ) / t * Parameter.buffer ε t r L)
  simpa only [Function.comp_def, ZeroWindow.meanBound, paperWindow, Parameter.averagedHits, Parameter.extendedLength,
    residueHeightMeanBound_eq, d.supportDensity_eq_model] using (h.add_const (d.residueHeightMeanBound / t)).add_const 1

/-- actual weighted good classes at every resonant scale.
-/
def uniformMeanBound {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε : ℝ) (L : ℕ) : ℝ :=
  (1 + Parameter.delta ε) * (L : ℝ) + Parameter.padding (c ^ t) ε +
    d.residueHeightMeanBound / t + 1

/-- actual weighted good classes at every resonant scale.
-/
theorem paperWindow_meanBound_le_uniform {c r t : ℕ} (d : Data c r)
    {ε : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (hr : 0 < r) (η : ℝ) (L N : ℕ) :
    (paperWindow d t ε η L N).meanBound d t ≤ uniformMeanBound d t ε L := by
  have hδ := (truncatedSupportDensity_bounds d.model (zeroSmallCutoff d.P₀ N)).2
  have hmult := mul_le_mul_of_nonneg_right hδ
    (show 0 ≤ (((L + Parameter.padding (c ^ t) ε : ℕ) : ℝ) +
      (r : ℝ) / t * Parameter.buffer ε t r L) by positivity)
  have hb := Parameter.scaled_buffer_le hε ht hr L
  unfold ZeroWindow.meanBound paperWindow uniformMeanBound
  push_cast at hmult ⊢
  nlinarith

/-- actual weighted good classes at every resonant scale.
-/
theorem uniformMeanBound_markov_tendsto_zero {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε : ℝ) :
    Tendsto (fun L : ℕ => uniformMeanBound d t ε L / ((Parameter.order L : ℝ) / 10))
      atTop (𝓝 0) := by
  have hi : Tendsto (fun L : ℕ => (1 : ℝ) / L) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim := (hi.const_mul (10 * (1 + Parameter.delta ε))).add
    ((hi.pow 2).const_mul (10 * ((Parameter.padding (c ^ t) ε : ℝ) + d.residueHeightMeanBound / t + 1)))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  unfold uniformMeanBound Parameter.order
  push_cast
  field_simp
  <;> ring

/-- actual weighted good classes at every resonant scale.
-/
theorem bad_height_mass_tendsto_zero {c r t : ℕ} (d : Data c r)
    (hc : 2 ≤ c) (ht : 1 ≤ t) (ε η : ℝ) (hη : 0 < η) (L : ℕ) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (zeroSmallCutoff d.P₀ N) : ℝ)) *
        (((range (supportModulus (zeroSmallCutoff d.P₀ N))).filter (fun s =>
          ¬∀ j ∈ Ioc 0 (zeroSiteCount d.P₀ (c ^ t) η N),
            (d.residueHeight (zeroSmallCutoff d.P₀ N) (s + j) : ℝ) ≤
              (activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ))).card : ℝ)) atTop (𝓝 0) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hS₀ := (zeroSmallCutoff_tendsto d.source.active_divergence).eventually
    (exceptional_primes_eventually_below d.model)
  have h := d.model.residueHeight_linear_maximal_mass_tendsto_zero hc
    (zeroSmallCutoff d.P₀) (zeroSiteCount d.P₀ (c ^ t) η)
    (fun N : ℕ => activeMass d.P₀ (N : ℝ))
    ((activeMass_tendsto_atTop d.source.active_divergence).comp tendsto_natCast_atTop_atTop)
    hS₀ (4 / (η * Real.log ((c ^ t : ℕ) : ℝ)) + 1)
    (Eventually.of_forall (fun N => by
      have hh := zeroSiteCount_succ_bound d.P₀ hB hη N
      linarith))
  apply h.congr'
  exact Eventually.of_forall (fun N => by
    apply congrArg (fun T : Finset ℕ =>
      (1 / (supportModulus (zeroSmallCutoff d.P₀ N) : ℝ)) * (T.card : ℝ))
    ext s
    simp only [mem_filter, not_forall, Classical.not_imp, not_le, exists_prop])

/-- actual weighted good classes at every resonant scale.
-/
theorem good_residues_mass_eventually {c r t : ℕ} (d : Data c r)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      1 - Parameter.delta ε / 2 ≤
        (((paperWindow d t ε η L N).goodResidues d t (Parameter.order L)
          (Parameter.delta ε) ((activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ))).card : ℝ) /
            supportModulus (zeroSmallCutoff d.P₀ N) := by
  have hδ : 0 < Parameter.delta ε := by unfold Parameter.delta; positivity
  have hLmean := (uniformMeanBound_markov_tendsto_zero d t ε).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < Parameter.delta ε / 5))
  filter_upwards [hLmean, eventually_ge_atTop 1] with L hLmean hL
  have hh := (bad_height_mass_tendsto_zero d hc ht ε η hη L).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < Parameter.delta ε / 10))
  have hS₀ := (zeroSmallCutoff_tendsto d.source.active_divergence).eventually (exceptional_primes_eventually_below d.model)
  filter_upwards [hh, hS₀] with N hh hS
  let f := paperWindow d t ε η L N
  have hkpos : (0 : ℝ) < Parameter.order L := by unfold Parameter.order; positivity
  have hu := (f.mean_Upsilon_le d hc t (by omega) hS).trans
    (paperWindow_meanBound_le_uniform d hε.le (by omega) (by omega) η L N)
  have hv := f.mean_Phi_le_one d hc t (by omega) hS
  have hm := three_exclusions_good_mass (supportModulus_pos f.w)
    (f.Upsilon d t) (f.Phi d t)
    (fun s => ∀ j ∈ Ioc 0 f.S,
      (d.residueHeight f.w (s + j) : ℝ) ≤ (activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ))
    ((Parameter.order L : ℝ) / 10) (5 / Parameter.delta ε) (uniformMeanBound d t ε L) 1
    (by positivity) (by positivity)
    (fun s _ => f.Upsilon_nonneg d t s) (fun s _ => f.Phi_nonneg d t s) hu hv
  have hvdiv : (1 : ℝ) / (5 / Parameter.delta ε) = Parameter.delta ε / 5 := by
    field_simp
  change 1 - uniformMeanBound d t ε L / ((Parameter.order L : ℝ) / 10) -
      1 / (5 / Parameter.delta ε) - _ ≤
        ((f.goodResidues d t (Parameter.order L) (Parameter.delta ε)
          ((activeMass d.P₀ (N : ℝ)) ^ (1 / 4 : ℝ))).card : ℝ) / supportModulus f.w at hm
  rw [hvdiv] at hm
  dsimp only [f, paperWindow] at hm ⊢
  linarith

end LambertDigits.MultiValue.Model.Resonant
