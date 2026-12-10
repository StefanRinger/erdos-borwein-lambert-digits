import LambertDigits.Normality.Divergence.ZeroGlobal
import LambertDigits.Normality.Divergence.ZeroActualClass
import LambertDigits.Normality.Divergence.ZeroWindowMass
import LambertDigits.Normality.Divergence.ZeroSupportNatural
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Limits

/-! # The finite sieve hypotheses at every active resonant scale -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Digits.Foundation.Resonant

/-- Paper: app:zero-blocks (Appendix F.4), the actual residue modulus
is negligible compared with N.
-/
theorem zeroSupportModulus_ratio_tendsto_zero (P : Set ℕ) :
    Tendsto (fun N : ℕ => (zeroSupportModulus P N : ℝ) / N)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul, neg_div] using
      log_power_mul_negative_rpow_tendsto_zero 0 (by norm_num : (0 : ℝ) < 1 / 2)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hlim
  filter_upwards [eventually_zeroSupportModulus_le_rpow P
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop (1 : ℕ)] with N hQ hN
  have hNp : (0 : ℝ) < N := by positivity
  calc
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / N := div_le_div_of_nonneg_right hQ hNp.le
    _ = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      calc
        _ = (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hNp _ _).symm
        _ = _ := by norm_num

/-- Paper: app:zero-blocks (Appendix F.4), distinct tested offsets
are eventually strictly smaller than every prime in the active window.
-/
theorem eventually_zeroSiteCount_lt_cutoff {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, zeroSiteCount P B η N < zeroSmallCutoff P N := by
  filter_upwards [(zeroSiteCount_div_cutoff_tendsto_zero hdiv hB hη).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
  have hw : (0 : ℝ) < zeroSmallCutoff P N := by exact_mod_cast zeroSmallCutoff_pos P N
  have hh := (div_lt_iff₀ hw).mp hN
  exact_mod_cast (show (zeroSiteCount P B η N : ℝ) < zeroSmallCutoff P N by linarith)

/-- Paper: lem:zero:laws (Lemma F.23), all finite sieve hypotheses
hold simultaneously at the literal active window for fixed L.
-/
theorem paperWindow_sieveSetup_eventually {a c r t L : ℕ} (d : MStarDataDiv a)
    {ε η : ℝ} (hc : 2 ≤ c) (ht : 1 ≤ t) (hη : 0 < η) (hL : 22 ≤ L) :
    ∀ᶠ N : ℕ in atTop, (paperWindow d c r t ε η L N).SieveSetup (N : ℝ)
      (Parameter.order L) (Parameter.level L) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  have hL1 : 1 ≤ L := by omega
  have hwlim : Tendsto (fun N : ℕ => (zeroSmallCutoff d.P₀ N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (zeroSmallCutoff_tendsto d.active_divergence)
  have hNlim : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNlim.eventually_ge_atTop (Real.exp 6),
    (zeroSupportModulus_ratio_tendsto_zero d.P₀).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (Parameter.primeCutoff_tendsto_atTop hL1).eventually_ge_atTop 1,
    hwlim.eventually_ge_atTop (max (4 * (Parameter.order L : ℝ))
      LambertDigits.Sieve.RelativeSieve.sieveThreshold),
    eventually_zeroSiteCount_lt_cutoff d.active_divergence hB hη,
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

/-- Paper: zero:local, the exact model prime window
is the already verified active window, including both endpoint conventions.
-/
theorem paperWindow_primeWindow_eq {a : ℕ} (d : MStarDataDiv a)
    (c r t : ℕ) (ε η : ℝ) (L N : ℕ) :
    (paperWindow d c r t ε η L N).primeWindow d =
      zeroActiveWindow d.P₀ (Parameter.level L : ℝ) N := by
  simp only [ZeroWindow.primeWindow, paperWindow, zeroActiveWindow, one_div]

/-- Paper: app:zero-blocks (Appendix F.4), regular-site factorization
is applicable on the same active window, including all exceptional primes.
-/
theorem paperWindow_geometry_eventually {a : ℕ} (d : MStarDataDiv a)
    (c r t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop,
      (paperWindow d c r t ε η L N).w ≤ (paperWindow d c r t ε η L N).z ∧
      ∀ p ∈ d.S₀, p ≤ (paperWindow d c r t ε η L N).w := by
  have hu0 : 0 < Parameter.level L := by unfold Parameter.level Parameter.order; positivity
  have hu : (1 : ℝ) ≤ Parameter.level L := by exact_mod_cast (show 1 ≤ Parameter.level L by omega)
  filter_upwards [eventually_zeroWindow_geometry d.P₀ hu,
    (zeroSmallCutoff_tendsto d.active_divergence).eventually
      (exceptional_primes_eventually_below d)] with N hgeom hS
  refine ⟨?_, hS⟩
  have h := Nat.floor_mono hgeom.1
  simpa only [paperWindow, zeroSmallCutoff, exponentialSqrtCutoff, one_div] using h

/-- Paper: zero:local, the exact constant two
for every model count and all sufficiently large natural scales.
-/
theorem literal_bernoulli_atom_eventually {a : ℕ} (d : MStarDataDiv a)
    (c r t : ℕ) (ε η : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      bernoulliAtom ((paperWindow d c r t ε η L N).primeWindow d) k ≤
        2 / Real.sqrt (activeMass d.P₀ (N : ℝ)) := by
  have hu0 : 0 < Parameter.level L := by unfold Parameter.level Parameter.order; positivity
  have hu : (1 : ℝ) ≤ Parameter.level L := by exact_mod_cast (show 1 ≤ Parameter.level L by omega)
  simpa only [paperWindow_primeWindow_eq] using
    eventually_zeroActiveWindow_atoms d.active_divergence hu

/-- Paper: lem:zero:class (Lemma F.24), the exact additive remainder
of all actual marked and unmarked comparisons vanishes uniformly in residues.
-/
theorem literal_bonferroni_remainder_tendsto_zero {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M) (f : ℕ → ZeroWindow)
    (hw : ∀ N, (f N).w = zeroSmallCutoff d.P₀ N)
    (hS : ∀ N, (f N).S = zeroSiteCount d.P₀ B η N) :
    Tendsto (fun N : ℕ => (f N).tupleRemainder (N : ℝ) k *
      (f N).tupleTestCount k M) atTop (𝓝 0) := by
  convert zeroClassActualRemainder_tendsto_zero d.active_divergence hB hη hk hM using 1
  funext N
  simp only [ZeroWindow.tupleRemainder, ZeroWindow.tupleTestCount,
    zeroTupleRemainder, zeroSupportModulus, zeroClassTestCount, hw N, hS N]

#check zeroSupportModulus_ratio_tendsto_zero
#check eventually_zeroSiteCount_lt_cutoff
#check paperWindow_sieveSetup_eventually
#check paperWindow_primeWindow_eq
#check paperWindow_geometry_eventually
#check literal_bernoulli_atom_eventually
#check literal_bonferroni_remainder_tendsto_zero
#print axioms zeroSupportModulus_ratio_tendsto_zero
#print axioms eventually_zeroSiteCount_lt_cutoff
#print axioms paperWindow_sieveSetup_eventually
#print axioms paperWindow_primeWindow_eq
#print axioms paperWindow_geometry_eventually
#print axioms literal_bernoulli_atom_eventually
#print axioms literal_bonferroni_remainder_tendsto_zero

end LambertDigits.Normality.Divergence
