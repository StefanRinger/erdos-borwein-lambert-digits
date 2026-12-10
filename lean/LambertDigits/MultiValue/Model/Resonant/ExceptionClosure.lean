import LambertDigits.MultiValue.Model.Resonant.FiniteExceptions
import LambertDigits.MultiValue.Model.Resonant.Global
import LambertDigits.MultiValue.Model.Resonant.FirstException
import LambertDigits.Normality.Divergence.ZeroWindowGeometry
import LambertDigits.Normality.Divergence.ZeroFirstException

/-! # The complete exceptional-event bound under active divergence -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry

/-- The actual four exceptions at the common positive tail exponent have the stated paper budget.
-/
theorem zeroExceptionFrequencyUpper {c r : ℕ} (d : Data c r) (t : ℕ) (hc : 2 ≤ c)
    (ht : 1 ≤ t) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop,
      (∀ᶠ N : ℕ in atTop,
        (paperWindow d t ε η L N).w ≤ (paperWindow d t ε η L N).z ∧
        ∀ p ∈ d.S₀, p ≤ (paperWindow d t ε η L N).w) ∧
      (∀ τ : ℝ, 0 < τ → ∀ᶠ N : ℕ in atTop,
        dyadicFrequency ((paperWindow d t ε η L N).exceptional d t) N ≤
          Parameter.beta (c ^ t) ε (heightBudget d) t r L + τ) := by
  have hB : 2 ≤ c ^ t := hc.trans (Nat.le_pow (by omega))
  let η := d.source.tailExponent
  have hη : 0 < η := d.source.tailExponent_pos
  refine ⟨η, hη, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hgeom : ∀ᶠ N : ℕ in atTop,
      (paperWindow d t ε η L N).w ≤ (paperWindow d t ε η L N).z ∧
      ∀ p ∈ d.S₀, p ≤ (paperWindow d t ε η L N).w := by
    simpa only [paperWindow, LambertDigits.Normality.Divergence.paperWindow, Data.model, Data.P₀, Data.S₀,
      MultiValueData.supportModel] using
      LambertDigits.Normality.Divergence.paperWindow_geometry_eventually d.model c r t ε η hL
  refine ⟨hgeom, ?_⟩
  intro τ hτ
  have hthreshold : (((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4 =
      1 / (4 * ((c ^ t : ℕ) : ℝ) ^ L) := by
    simp only [one_div, mul_inv_rev, div_eq_mul_inv, one_mul]
  have h1 : Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      ((paperWindow d t ε η L N).x1 d t) N) atTop (𝓝 0) := by
    have hδ : (0 : ℝ) < (((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4 := by
      have hc0 : 0 < c := by omega
      positivity
    change Tendsto (fun N : ℕ => LambertDigits.Resonance.ZeroBlocks.dyadicFrequency
      (firstException (zeroSmallCutoff d.P₀ N)
        (zeroSiteCount d.P₀ (c ^ t) d.source.tailExponent N) (c ^ t) d.coeff
        ((((c ^ t : ℕ) : ℝ) ^ L)⁻¹ / 4)) N) atTop (𝓝 0)
    exact LambertDigits.MultiValue.Model.Resonant.zeroFirstException_tendsto_zero d.source hB (fun _ _ => rfl) hδ
  have hsmall : ∀ᶠ N : ℕ in atTop,
      LambertDigits.Resonance.ZeroBlocks.dyadicFrequency ((paperWindow d t ε η L N).x1 d t) N < τ :=
    h1.eventually (gt_mem_nhds hτ)
  filter_upwards [hgeom, hsmall, eventually_zeroSiteCount_le_index d.P₀ hB hη,
    Parameter.factorial_tail_eventually_le_rho1 ε t r hL,
    Parameter.rankin_tail_eventually_le_rho2 hL, eventually_ge_atTop (2 : ℕ)]
    with N hgeo hx hSN hfact hrank hN
  let f := paperWindow d t ε η L N
  have hf : f.factorialTail d (3 * N) ≤ Parameter.rho1 ε t r L := by
    apply hfact (f.upperPrimes d (3 * N))
    intro p hp
    obtain ⟨hpX, hP, hpz⟩ := mem_filter.mp hp
    obtain ⟨hp3N, hprime⟩ := Nat.mem_primesLE.mp hpX
    refine ⟨hprime, ?_, hp3N⟩
    simpa only [f, paperWindow, ZeroWindow.legacyWindow, Parameter.primeCutoff,
      Parameter.upperCutoff, one_div] using hpz
  have hk : f.rankinTail d (Parameter.rankinTilt L N) ≤ Parameter.rho2 L := by
    apply hrank (f.middlePrimes d)
    intro p hp
    simpa only [f, paperWindow, ZeroWindow.legacyWindow, Parameter.primeCutoff,
      Parameter.upperCutoff, one_div]
      using (mem_filter.mp hp).1
  have htilt : 0 ≤ Parameter.rankinTilt L N := Parameter.rankinTilt_nonneg hL hN
  have hcut : 0 < f.cut := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by omega)) _
  have hbound := f.exceptional_frequency_le d hc (by omega) hSN hgeo.1 hgeo.2 t
    (by omega) htilt hcut
  have hcoef : 0 ≤ 3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
      d.residueHeightMeanBound := by
    have hH := f.one_le_heightMeanBound d
    positivity
  have herror := mul_le_mul_of_nonneg_left (add_le_add hf hk) hcoef
  have hpaper : 3 * (((f.L + f.L₀ : ℕ) : ℝ) + (r : ℝ) / t * f.Δ + 6) *
      d.residueHeightMeanBound * (f.factorialTail d (3 * N) +
        f.rankinTail d (Parameter.rankinTilt L N)) ≤
      Parameter.beta (c ^ t) ε (heightBudget d) t r L := by
    simpa only [f, paperWindow, Parameter.beta, Parameter.extendedLength,
      residueHeightMeanBound_eq] using herror
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.exceptional d t) N ≤ _
  change LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.x1 d t) N < τ at hx
  linarith

#print axioms zeroExceptionFrequencyUpper

end LambertDigits.MultiValue.Model.Resonant
