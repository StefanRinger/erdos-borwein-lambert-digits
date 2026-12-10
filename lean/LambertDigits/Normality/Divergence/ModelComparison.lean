import LambertDigits.Normality.Divergence.ModelGeometry
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelComparison

/-! # Uniform comparison of the active full-count vector

The class-free model theorem is used directly. No Mertens hypothesis
occurs in the statements. All residue classes and all read offsets are retained.
-/

noncomputable section
open Filter Finset Real
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators
namespace LambertDigits.Normality.Divergence.MStarDataDiv
variable {a : ℕ}

/-- Paper: lem:model (Lemma F.6), the actual full vector of divisibility counts. -/
def fullCountVector (d : MStarDataDiv a) (B Y n : ℕ) : Fin (d.countDimension B Y) → ℕ :=
  LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts (d.countDimension B Y)
    (d.activeWindowPrimes (Y : ℝ)) n

/-- Paper: lem:model (Lemma F.6), the full independent Poisson reference law. -/
def referenceCountLaw (d : MStarDataDiv a) (B Y : ℕ) :
    (Fin (d.countDimension B Y) → ℕ) → ℝ :=
  poissonProductWeight (fun _ => d.activeWindowMass (Y : ℝ))

/-- Paper: lem:model (Lemma F.6), total variation in one actual residue class. -/
def countModelTV (d : MStarDataDiv a) (B Y s : ℕ) : ℝ :=
  countableTV (apLaw (d.fullCountVector B Y) (d.activeSampleSizeNat Y) (d.modulusNat Y) s)
    (d.referenceCountLaw B Y)

/-- Paper: lem:model (Lemma F.6), the ordinary average over all residues. -/
def meanCountModelTV (d : MStarDataDiv a) (B Y : ℕ) : ℝ :=
  (∑ s ∈ range (d.modulusNat Y), d.countModelTV B Y s) / (d.modulusNat Y : ℝ)

/-- Paper: lem:model (Lemma F.6), positivity of the literal full reference law. -/
theorem referenceCountLaw_nonneg (d : MStarDataDiv a) (B Y : ℕ)
    (x : Fin (d.countDimension B Y) → ℕ) : 0 ≤ d.referenceCountLaw B Y x :=
  poissonProductWeight_nonneg (fun _ => d.activeWindowMass_nonneg (Y : ℝ)) x

/-- Paper: lem:model (Lemma F.6), total mass one of the full reference law. -/
theorem referenceCountLaw_hasSum (d : MStarDataDiv a) (B Y : ℕ) :
    HasSum (d.referenceCountLaw B Y) 1 :=
  hasSum_poissonProductWeight (fun _ => d.activeWindowMass_nonneg (Y : ℝ))

/-- Paper: lem:model (Lemma F.6), quantitative comparison uniform over
    every actual residue class at every sufficiently large output scale. -/
theorem countModelTV_bound_eventually (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop, ∀ s : Fin (d.modulusNat Y),
      d.countModelTV B Y s.val ≤ 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hmodel⟩ :=
    LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts_model_uniform
  have hNlim : Tendsto (fun Y : ℕ => (d.activeSampleSizeNat Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp d.activeSampleSizeNat_tendsto
  have hAlim : Tendsto (fun Y : ℕ => d.activeScale (Y : ℝ)) atTop atTop :=
    d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop
  filter_upwards [hNlim.eventually_ge_atTop N₀, hAlim.eventually_ge_atTop xi₀,
    d.eventually_activeScale_le_loglog_sampleSize,
    d.eventually_modulusNat_le_sampleSize_rpow (1 / 8) (by norm_num),
    d.eventually_countDimension_le_cube hB,
    d.eventually_activePrime_model_conditions] with Y hN hA hlog hQ hR hP
  intro s
  have h := hmodel (d.activeSampleSizeNat Y) (d.activeScale (Y : ℝ)) hN hA hlog
    (d.modulusNat Y) (d.modulusNat_pos Y) hQ
    (d.countDimension B Y) (d.activeWindowPrimes (Y : ℝ)) hR hP s
  have hcounts : d.fullCountVector B Y =
      LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts (d.countDimension B Y)
        (d.activeWindowPrimes (Y : ℝ)) := rfl
  simpa only [countModelTV, hcounts, referenceCountLaw,
    d.activeWindowMass_eq_sum_inv] using h

/-- Paper: lem:model (Lemma F.6), nonnegativity of the actual mean error. -/
theorem meanCountModelTV_nonneg (d : MStarDataDiv a) (B Y : ℕ) :
    0 ≤ d.meanCountModelTV B Y := by
  unfold meanCountModelTV countModelTV countableTV
  positivity

/-- Paper: lem:model (Lemma F.6), quantitative bound after the actual
    residue average, without an extra number-of-residues factor. -/
theorem meanCountModelTV_bound_eventually (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      d.meanCountModelTV B Y ≤ 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
  filter_upwards [d.countModelTV_bound_eventually hB] with Y hbound
  have hsum : (∑ s ∈ range (d.modulusNat Y), d.countModelTV B Y s) ≤
      ∑ _s ∈ range (d.modulusNat Y), 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ) := by
    apply sum_le_sum
    intro s hs
    exact hbound ⟨s, mem_range.mp hs⟩
  have hdiv := div_le_div_of_nonneg_right hsum
    (Nat.cast_nonneg (d.modulusNat Y) : (0 : ℝ) ≤ d.modulusNat Y)
  have hQne : (d.modulusNat Y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (d.modulusNat_pos Y).ne'
  simpa only [meanCountModelTV, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hQne] using hdiv

/-- Paper: lem:model (Lemma F.6), actual full-vector total variation
    tends to zero at every output scale under divergence alone. -/
theorem meanCountModelTV_tendsto_zero (d : MStarDataDiv a) {B : ℕ}
    (hB : 2 ≤ B) :
    Tendsto (d.meanCountModelTV B) atTop (nhds 0) := by
  have hAlim : Tendsto (fun Y : ℕ => d.activeScale (Y : ℝ)) atTop atTop :=
    d.activeScale_tendsto.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun Y : ℕ => 4 / d.activeScale (Y : ℝ) ^ (4 : ℕ))
      atTop (nhds 0) := by
    have hh := (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hAlim)).const_mul 4
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using hh
  exact squeeze_zero' (Eventually.of_forall (d.meanCountModelTV_nonneg B))
    (d.meanCountModelTV_bound_eventually hB) he

set_option pp.fullNames true
#check @referenceCountLaw_nonneg
#print axioms referenceCountLaw_nonneg
#check @referenceCountLaw_hasSum
#print axioms referenceCountLaw_hasSum
#check @countModelTV_bound_eventually
#print axioms countModelTV_bound_eventually
#check @meanCountModelTV_nonneg
#print axioms meanCountModelTV_nonneg
#check @meanCountModelTV_bound_eventually
#print axioms meanCountModelTV_bound_eventually
#check @meanCountModelTV_tendsto_zero
#print axioms meanCountModelTV_tendsto_zero
end LambertDigits.Normality.Divergence.MStarDataDiv
