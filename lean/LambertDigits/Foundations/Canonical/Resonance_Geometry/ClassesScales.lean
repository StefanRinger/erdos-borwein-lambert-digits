import LambertDigits.Foundations.Canonical.Resonance_Geometry.Jensen

/-!
# The actual good classes on the paper's scales

This module keeps the order of limits explicit: a fixed L is chosen before
any eventual statement in N.  The support and height are never treated as
independent random variables.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant

lemma truncatedSupportDensity_bounds {a : ℕ} (d : MStarData a) (w : ℕ) :
    0 ≤ truncatedSupportDensity d w ∧ truncatedSupportDensity d w ≤ 1 := by
  have hQ : (0 : ℝ) < supportModulus w := by exact_mod_cast supportModulus_pos w
  unfold truncatedSupportDensity predicateResidueDensity
  constructor
  · positivity
  · apply (div_le_one hQ).mpr
    exact_mod_cast (card_filter_le (range (supportModulus w)) (truncatedSupport d w)).trans_eq
      (card_range _)

theorem resonance_modulus_ratio_tendsto_zero :
    Tendsto (fun N : ℕ => (resonanceSupportModulus N : ℝ) / N) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul, neg_div] using
      log_power_mul_negative_rpow_tendsto_zero 0 (by norm_num : (0 : ℝ) < 1 / 2)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hlim
  filter_upwards [resonanceSupportModulus_le_rpow_eventually (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with N hQ hN
  have hNp : (0 : ℝ) < N := by positivity
  calc
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / N := div_le_div_of_nonneg_right hQ hNp.le
    _ = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      calc
        _ = (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hNp _ _).symm
        _ = _ := by norm_num

theorem paperWindow_sieveSetup_eventually {c r t L : ℕ} {ε η : ℝ}
    (hc : 2 ≤ c) (ht : 1 ≤ t) (hη : 0 < η) (hL : 22 ≤ L) :
    ∀ᶠ N : ℕ in atTop, (paperWindow c r t ε η L N).SieveSetup (N : ℝ)
      (Parameter.order L) (Parameter.level L) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hL1 : 1 ≤ L := by omega
  have hwlim : Tendsto (fun N : ℕ => (resonanceSmallCutoff N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp resonanceSmallCutoff_tendsto_atTop
  have hNlim : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNlim.eventually_ge_atTop (Real.exp 6),
    (resonance_modulus_ratio_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
    (Parameter.primeCutoff_tendsto_atTop hL1).eventually_ge_atTop 1,
    hwlim.eventually_ge_atTop (max (4 * (Parameter.order L : ℝ)) LambertDigits.Sieve.RelativeSieve.sieveThreshold),
    Parameter.window_lt_smallCutoff_eventually hB hη,
    eventually_ge_atTop 1] with N hN hQ hz hw hS hN1
  refine ⟨?_, Parameter.squared_sieve_level hL, hN, ?_, ?_, ?_, hw, hS, rfl⟩
  · unfold Parameter.order
    nlinarith
  · have hNp : (0 : ℝ) < N := by positivity
    have hh := (div_lt_iff₀ hNp).mp hQ
    change 2 * (resonanceSupportModulus N : ℝ) ≤ N
    linarith
  · simpa only [paperWindow, Parameter.primeCutoff, Parameter.upperCutoff, one_div] using hz
  · exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)

theorem paperWindow_primeWindow_eq {a : ℕ} (d : MStarData a)
    (c r t : ℕ) (ε η : ℝ) (L N : ℕ) :
    (paperWindow c r t ε η L N).primeWindow d =
      resonanceActiveWindow d.P₀ (Parameter.level L : ℝ) N := by
  ext p
  simp only [Window.primeWindow, paperWindow, resonanceActiveWindow,
    activePrimeWindow, mem_filter, one_div, and_assoc]

theorem paperWindow_primeWindow_subset {a : ℕ} (d : MStarData a)
    (c r t : ℕ) (ε η : ℝ) (L N : ℕ) :
    (paperWindow c r t ε η L N).primeWindow d ⊆
      middleWindow (paperWindow c r t ε η L N).w (paperWindow c r t ε η L N).z := by
  intro p hp
  obtain ⟨hpz, hpP, hpw⟩ := mem_filter.mp hp
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.mp hpz
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpw, hpz⟩, hpp⟩

theorem literal_bernoulli_atom_eventually {a : ℕ} (d : MStarData a)
    (c r t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ,
      bernoulliAtom ((paperWindow c r t ε η L N).primeWindow d) κ ≤
        6 / Real.sqrt (d.κ₀ * paperLogScale N) := by
  have hu : (0 : ℝ) < Parameter.level L := by
    unfold Parameter.level Parameter.order
    positivity
  filter_upwards [d.active_window_mean_eventually hu,
    resonanceSmallCutoff_tendsto_atTop.eventually_ge_atTop 2] with N hmean hw
  intro κ
  apply active_bernoulliAtom_le_six_div_sqrt hw
    (paperWindow_primeWindow_subset d c r t ε η L N) hmean.1
  simpa only [paperWindow_primeWindow_eq] using hmean.2

def atomEnvelope {c r : ℕ} (d : MStarData (c ^ r)) (t : ℕ) (ε : ℝ) (L N : ℕ) : ℝ :=
  (((t * (L + Parameter.padding (c ^ t) ε) : ℕ) : ℝ) +
      (r : ℝ) * Parameter.buffer ε t r L + (paperLogScale N) ^ (1 / 4 : ℝ)) *
    6 / Real.sqrt (d.κ₀ * paperLogScale N)

theorem atomEnvelope_tendsto_zero {c r : ℕ} (d : MStarData (c ^ r))
    (t : ℕ) (ε : ℝ) (L : ℕ) :
    Tendsto (atomEnvelope d t ε L) atTop (𝓝 0) :=
  local_atom_envelope_tendsto_zero _ _ d.κ₀_pos

theorem modelHit_le_atomEnvelope_eventually {c r t : ℕ}
    (d : MStarData (c ^ r)) (hr : 1 ≤ r) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ atomEnvelope d t ε L N ∧
      ∀ s ∈ (paperWindow c r t ε η L N).goodResidues d c r t
          (Parameter.order L) (Parameter.delta ε) ((paperLogScale N) ^ (1 / 4 : ℝ)),
        ∀ j ∈ Ioc 0 (paperWindow c r t ε η L N).S,
          (paperWindow c r t ε η L N).modelHit d c r t s j ≤ atomEnvelope d t ε L N := by
  filter_upwards [literal_bernoulli_atom_eventually d c r t ε η hL,
    paperLogScale_tendsto_atTop.eventually_ge_atTop 0] with N hatom hscale
  have hnonneg : 0 ≤ atomEnvelope d t ε L N := by
    unfold atomEnvelope
    positivity
  refine ⟨hnonneg, ?_⟩
  intro s hs j hj
  have hh := (paperWindow c r t ε η L N).modelHit_le_on_goodResidues d
    c r t (Parameter.order L) s j (Parameter.delta ε) ((paperLogScale N) ^ (1 / 4 : ℝ))
    (6 / Real.sqrt (d.κ₀ * paperLogScale N)) (by omega) (by positivity)
    (fun κ _ => hatom κ) hs hj
  convert hh using 1 <;>
    simp only [paperWindow, Window.width, atomEnvelope] <;> ring

theorem paperWindow_meanBound_tendsto {c r : ℕ} (d : MStarData (c ^ r))
    (t : ℕ) (ε η : ℝ) (L : ℕ) :
    Tendsto (fun N : ℕ => (paperWindow c r t ε η L N).meanBound d c r t) atTop
      (𝓝 (Parameter.averagedHits (c ^ t) ε (supportDensity d.coeff) (heightBudget d c) t r L)) := by
  have h := ((truncatedSupportDensity_tendsto d).comp resonanceSmallCutoff_tendsto_atTop).mul_const
    (((L + Parameter.padding (c ^ t) ε : ℕ) : ℝ) + (r : ℝ) / t * Parameter.buffer ε t r L)
  simpa only [Function.comp_def, Window.meanBound, paperWindow, Parameter.averagedHits, Parameter.extendedLength,
    residueHeightMeanBound_eq] using (h.add_const (d.residueHeightMeanBound c / t)).add_const 1

def uniformMeanBound {c r : ℕ} (d : MStarData (c ^ r))
    (t : ℕ) (ε : ℝ) (L : ℕ) : ℝ :=
  (1 + Parameter.delta ε) * (L : ℝ) + Parameter.padding (c ^ t) ε +
    d.residueHeightMeanBound c / t + 1

theorem paperWindow_meanBound_le_uniform {c r t : ℕ} (d : MStarData (c ^ r))
    {ε : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (hr : 0 < r) (η : ℝ) (L N : ℕ) :
    (paperWindow c r t ε η L N).meanBound d c r t ≤ uniformMeanBound d t ε L := by
  have hδ := (truncatedSupportDensity_bounds d (resonanceSmallCutoff N)).2
  have hmult := mul_le_mul_of_nonneg_right hδ
    (show 0 ≤ (((L + Parameter.padding (c ^ t) ε : ℕ) : ℝ) +
      (r : ℝ) / t * Parameter.buffer ε t r L) by positivity)
  have hb := Parameter.scaled_buffer_le hε ht hr L
  unfold Window.meanBound paperWindow uniformMeanBound
  push_cast at hmult ⊢
  nlinarith

theorem uniformMeanBound_markov_tendsto_zero {c r : ℕ} (d : MStarData (c ^ r))
    (t : ℕ) (ε : ℝ) :
    Tendsto (fun L : ℕ => uniformMeanBound d t ε L / ((Parameter.order L : ℝ) / 10))
      atTop (𝓝 0) := by
  have hi : Tendsto (fun L : ℕ => (1 : ℝ) / L) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim := (hi.const_mul (10 * (1 + Parameter.delta ε))).add
    ((hi.pow 2).const_mul (10 * ((Parameter.padding (c ^ t) ε : ℝ) + d.residueHeightMeanBound c / t + 1)))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  unfold uniformMeanBound Parameter.order
  push_cast
  field_simp
  <;> ring

/-- The probability of a bad height maximum is the exact finite-residue
quantity used in the good-class definition. -/
theorem bad_height_mass_tendsto_zero {c r t : ℕ} (d : MStarData (c ^ r))
    (hc : 2 ≤ c) (ht : 1 ≤ t) (ε η : ℝ) (hη : 0 < η) (L : ℕ) :
    Tendsto (fun N : ℕ =>
      (1 / (supportModulus (resonanceSmallCutoff N) : ℝ)) *
        (((range (supportModulus (resonanceSmallCutoff N))).filter (fun s =>
          ¬∀ j ∈ Ioc 0 (Parameter.window (c ^ t) η N),
            (d.residueHeight c (resonanceSmallCutoff N) (s + j) : ℝ) ≤
              (paperLogScale N) ^ (1 / 4 : ℝ))).card : ℝ)) atTop (𝓝 0) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hS₀ := resonanceSmallCutoff_tendsto_atTop.eventually (exceptional_primes_eventually_below d)
  have h := d.residueHeight_loglog_maximal_mass_tendsto_zero hc resonanceSmallCutoff
    (Parameter.window (c ^ t) η) hS₀ (4 / (η * Real.log ((c ^ t : ℕ) : ℝ)) + 1)
    (Parameter.window_bound hB hη)
  apply h.congr'
  exact Eventually.of_forall (fun N => by
    apply congrArg (fun T : Finset ℕ =>
      (1 / (supportModulus (resonanceSmallCutoff N) : ℝ)) * (T.card : ℝ))
    ext s
    simp only [mem_filter, not_forall, Classical.not_imp, not_le, exists_prop,
      paperLogScale])

theorem good_residues_mass_eventually {c r t : ℕ} (d : MStarData (c ^ r))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      1 - Parameter.delta ε / 2 ≤
        (((paperWindow c r t ε η L N).goodResidues d c r t (Parameter.order L)
          (Parameter.delta ε) ((paperLogScale N) ^ (1 / 4 : ℝ))).card : ℝ) /
            supportModulus (resonanceSmallCutoff N) := by
  have hδ : 0 < Parameter.delta ε := by unfold Parameter.delta; positivity
  have hLmean := (uniformMeanBound_markov_tendsto_zero d t ε).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < Parameter.delta ε / 5))
  filter_upwards [hLmean, eventually_ge_atTop 1] with L hLmean hL
  have hh := (bad_height_mass_tendsto_zero d hc ht ε η hη L).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < Parameter.delta ε / 10))
  have hS₀ := resonanceSmallCutoff_tendsto_atTop.eventually (exceptional_primes_eventually_below d)
  filter_upwards [hh, hS₀] with N hh hS
  let f := paperWindow c r t ε η L N
  have hkpos : (0 : ℝ) < Parameter.order L := by unfold Parameter.order; positivity
  have hu := (f.mean_Upsilon_le d hc r t (by omega) hS).trans
    (paperWindow_meanBound_le_uniform d hε.le (by omega) (by omega) η L N)
  have hv := f.mean_Phi_le_one d hc r t (by omega) hS
  have hm := three_exclusions_good_mass (supportModulus_pos f.w)
    (f.Upsilon d c r t) (f.Phi d c r t)
    (fun s => ∀ j ∈ Ioc 0 f.S,
      (d.residueHeight c f.w (s + j) : ℝ) ≤ (paperLogScale N) ^ (1 / 4 : ℝ))
    ((Parameter.order L : ℝ) / 10) (5 / Parameter.delta ε) (uniformMeanBound d t ε L) 1
    (by positivity) (by positivity)
    (fun s _ => f.Upsilon_nonneg d c r t s) (fun s _ => f.Phi_nonneg d c r t s) hu hv
  have hvdiv : (1 : ℝ) / (5 / Parameter.delta ε) = Parameter.delta ε / 5 := by
    field_simp
  change 1 - uniformMeanBound d t ε L / ((Parameter.order L : ℝ) / 10) -
      1 / (5 / Parameter.delta ε) - _ ≤
        ((f.goodResidues d c r t (Parameter.order L) (Parameter.delta ε)
          ((paperLogScale N) ^ (1 / 4 : ℝ))).card : ℝ) / supportModulus f.w at hm
  rw [hvdiv] at hm
  dsimp only [f, paperWindow] at hm ⊢
  linarith

#print axioms paperWindow_sieveSetup_eventually
#print axioms literal_bernoulli_atom_eventually
#print axioms paperWindow_meanBound_tendsto
#print axioms good_residues_mass_eventually

end LambertDigits.Resonance.Geometry
