import LambertDigits.MultiValue.Model.Resonant.Global
import LambertDigits.MultiValue.Model.Resonant.ActualClass
import LambertDigits.MultiValue.Model.Resonant.WindowAtoms
import LambertDigits.Normality.Divergence.ZeroWindowGeometry

/-! # The finite sieve and weighted atoms at the genuine resonant scales -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Digits.Foundation.Resonant LambertDigits.Normality.Divergence

/-- every displayed finite sieve inequality holds
at the literal scales before any residue or coefficient conditioning.
-/
theorem paperWindow_sieveSetup_eventually {c r t L : ℕ} (d : Data c r)
    {ε η : ℝ} (hc : 2 ≤ c) (ht : 1 ≤ t) (hη : 0 < η) (hL : 22 ≤ L) :
    ∀ᶠ N : ℕ in atTop, (paperWindow d t ε η L N).SieveSetup (N : ℝ)
      (Parameter.order L) (Parameter.level L) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hL1 : 1 ≤ L := by omega
  have hwlim : Tendsto (fun N : ℕ => (zeroSmallCutoff d.P₀ N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (zeroSmallCutoff_tendsto d.source.active_divergence)
  have hNlim : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNlim.eventually_ge_atTop (Real.exp 6),
    (zeroSupportModulus_ratio_tendsto_zero d.P₀).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (Parameter.primeCutoff_tendsto_atTop hL1).eventually_ge_atTop 1,
    hwlim.eventually_ge_atTop (max (4 * (Parameter.order L : ℝ))
      LambertDigits.Sieve.RelativeSieve.sieveThreshold),
    eventually_zeroSiteCount_lt_cutoff d.source.active_divergence hB hη,
    eventually_ge_atTop (1 : ℕ)] with N hN hQ hz hw hS hN1
  refine ⟨?_, Parameter.squared_sieve_level hL, hN, ?_, ?_, ?_, hw, hS, rfl⟩
  · unfold Parameter.order
    nlinarith
  · have hNp : (0 : ℝ) < N := by positivity
    have hh := (div_lt_iff₀ hNp).mp hQ
    change 2 * (zeroSupportModulus d.P₀ N : ℝ) ≤ N
    linarith
  · simpa only [paperWindow, Parameter.primeCutoff, Parameter.upperCutoff, one_div] using hz
  · exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- actual weighted resonant window geometry.
-/
theorem paperWindow_primeWindow_eq {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε η : ℝ) (L N : ℕ) :
    (paperWindow d t ε η L N).primeWindow d =
      zeroActiveWindow d.P₀ (Parameter.level L : ℝ) N := by
  simp only [ZeroWindow.primeWindow, paperWindow, zeroActiveWindow, one_div]

/-- actual weighted resonant window geometry.
-/
theorem paperWindow_geometry_eventually {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop,
      (paperWindow d t ε η L N).w ≤ (paperWindow d t ε η L N).z ∧
      ∀ p ∈ d.S₀, p ≤ (paperWindow d t ε η L N).w := by
  have hu0 : 0 < Parameter.level L := by unfold Parameter.level Parameter.order; positivity
  have hu : (1 : ℝ) ≤ Parameter.level L := by exact_mod_cast (show 1 ≤ Parameter.level L by omega)
  filter_upwards [eventually_zeroWindow_geometry d.P₀ hu,
    (zeroSmallCutoff_tendsto d.source.active_divergence).eventually
      (exceptional_primes_eventually_below d.model)] with N hgeom hS
  refine ⟨?_, hS⟩
  have h := Nat.floor_mono hgeom.1
  simpa only [paperWindow, zeroSmallCutoff, exponentialSqrtCutoff, one_div] using h

/-- actual weighted resonant window geometry.
-/
theorem literal_weighted_atom_eventually {c r : ℕ} (d : Data c r)
    (t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      d.weightedAtom ((paperWindow d t ε η L N).primeWindow d) k ≤
        (2 * Real.sqrt (d.rank : ℝ)) / Real.sqrt (activeMass d.P₀ (N : ℝ)) := by
  have hu0 : 0 < Parameter.level L := by unfold Parameter.level Parameter.order; positivity
  have hu : (1 : ℝ) ≤ Parameter.level L := by exact_mod_cast (show 1 ≤ Parameter.level L by omega)
  simpa only [paperWindow_primeWindow_eq] using
    d.zeroWindow_atoms_eventually hu

/-- actual weighted resonant window geometry.
-/
theorem literal_bonferroni_remainder_tendsto_zero {c r B : ℕ} (d : Data c r)
    (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M) (f : ℕ → ZeroWindow)
    (hw : ∀ N, (f N).w = zeroSmallCutoff d.P₀ N)
    (hS : ∀ N, (f N).S = zeroSiteCount d.P₀ B η N) :
    Tendsto (fun N : ℕ => (f N).tupleRemainder (N : ℝ) k *
      (f N).tupleTestCount k M) atTop (𝓝 0) := by
  convert zeroClassActualRemainder_tendsto_zero d.source.active_divergence hB hη hk hM using 1
  funext N
  simp only [ZeroWindow.tupleRemainder, ZeroWindow.tupleTestCount,
    zeroTupleRemainder, zeroSupportModulus, zeroClassTestCount, hw N, hS N]

end LambertDigits.MultiValue.Model.Resonant
