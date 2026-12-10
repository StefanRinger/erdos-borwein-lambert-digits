/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.Assumptions
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ScaleGeometry

/-! # Uniform short-interval estimates after arbitrary local prime changes

The distance-cutoff and finite-change lemmas are reused unchanged. The final
MRT-to-SI calculation is adapted from `Correlation/SIInput.lean`; its fully active
prime-distance premise is replaced by the free-scale distance premise of
Proposition E.12. All constants are chosen before the functions and scales.
The existing proved MRT input is inserted separately in `DistanceSIClosed`.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Paper: prop:AS-distance (Proposition E.12), mass of the changed prime values. -/
theorem completionPrimeMass_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L : ℝ, 1 ≤ L →
      (∑ p ∈ completionPrimes L, (1 : ℝ) / p) ≤ Real.log L + C := by
  obtain ⟨C, hC, hbound⟩ := si_prime_change_mass
  refine ⟨C, hC, ?_⟩
  intro L hL
  have hsub : completionPrimes L ⊆ primesUpTo ⌊Real.exp L⌋₊ := by
    intro p hp
    obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr, hprime⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    (hbound L hL)

/-- Paper: prop:AS-distance (Proposition E.12), SI after arbitrary supply-prime changes. -/
theorem distanceSI_of_mrt (hMRT : MRTShortExponentialInput) : DistanceSIInput := by
  obtain ⟨Cm, hCm, hmass⟩ := completionPrimeMass_bound
  obtain ⟨K, hK, htransfer⟩ := uniformDistance_to_mrt_primeChange
  obtain ⟨C, hC, hraw⟩ := originalShortIntervalSum_of_mrt hMRT
  let B₀ : ℝ := max 1 (6 * C)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  have hall : ∀ᶠ L : ℝ in atTop,
      Cm + K ≤ Real.log L ∧
      (∀ Z D : ℕ,
        (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ D →
        (D : ℝ) ≤ Real.exp (2 * L) →
        Real.exp ((1 / 2 : ℝ) * L ^ (1000 : ℝ)) ≤ Z →
        mrtShortError Z D ≤ 2 * L ^ (-4 / 5 : ℝ)) := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Cm + K)),
      eventually_mrtShortError_cutoffs] with L hlog herr
    exact ⟨hlog, herr⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hall
  refine ⟨B₀, max 2 L₀, hB₀, le_max_left _ _, ?_⟩
  intro L hLlarge X hgeom g f hg hf heq hdist x hxlo hxhi η hηlo hηhi
  obtain ⟨hlog, herrScale⟩ := hL₀ L ((le_max_right _ _).trans hLlarge)
  have hLone : 1 ≤ L := hgeom.L_one
  have hmassL := hmass L hLone
  have hgBounded := unitBoundedMultiplicative_oneBounded hg
  have hfBounded := unitBoundedMultiplicative_oneBounded hf
  have hfMult := unitBoundedMultiplicative_multiplicative hf
  have hdistNat : UniformDistance g ⌊X ^ (2 : ℕ)⌋₊
      ((2 * L) ^ (5 : ℕ)) (24 * Real.log L) := by
    apply uniformDistance_of_distQ (sq_nonneg X)
    intro q hq hqQ χ t ht
    exact hdist q (by omega) hqQ χ t ht
  let M : ℝ := 24 * Real.log L -
    2 * (∑ p ∈ completionPrimes L, (1 : ℝ) / p) - K
  have hM : 20 * Real.log L ≤ M := by
    dsimp [M]
    linarith
  intro D hDlo hDhi Y hYlo hYhi α
  obtain ⟨hY, hD, hDY, hZ, hZN, hNZpow, hZlarge, _hQX⟩ :=
    hgeom.window hxlo hxhi hηhi hDlo hDhi hYlo hYhi
  have hQL : mrtModulusCutoff (⌊Y⌋₊ + 1) D ≤ (2 * L) ^ (5 : ℕ) :=
    mrtModulusCutoff_le_twice_scale (by linarith) (by omega) hDhi
  have hMRT : MRTDistanceLowerBound f (⌊Y⌋₊ + 1) D M := by
    exact htransfer g f hgBounded hfBounded (completionPrimes L)
      ⌊X ^ (2 : ℕ)⌋₊ (⌊Y⌋₊ + 1) D ((2 * L) ^ (5 : ℕ)) (24 * Real.log L)
      (fun p hp _ hpP => heq p hp hpP) hZ hZN hNZpow hQL hdistNat
  have hbound := hraw f hfMult hfBounded D Y M hD hDY hMRT α
  have hshortError : mrtShortError (⌊Y⌋₊ + 1) D ≤ 2 * L ^ (-4 / 5 : ℝ) := by
    apply herrScale (⌊Y⌋₊ + 1) D
    · simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hDlo
    · exact hDhi
    · exact hZlarge
  have htotalError : Real.exp (-M / 20) + mrtShortError (⌊Y⌋₊ + 1) D ≤
      3 * L ^ (-4 / 5 : ℝ) := by
    have he := si_distance_exponential hLone hM
    linarith
  have hpow0 : 0 ≤ L ^ (-4 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hbound' := originalShortIntervalSum_of_mrt_error hC.le hY hbound htotalError
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hpow0)
  have hCB : 2 * C * 3 ≤ B₀ := by
    dsimp [B₀]
    linarith [le_max_right (1 : ℝ) (6 * C)]
  have hY0 : 0 ≤ Y := by linarith
  exact hbound'.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB hY0)
        (Nat.cast_nonneg D)) hpow0)

/-- Paper: prop:AS-distance (Proposition E.12), the SI conclusion at a free admissible scale. -/
theorem distanceSIOfScale_of_mrt (hMRT : MRTShortExponentialInput)
    (A₀ : ℕ) (hA₀ : 1000 ≤ A₀) :
    ∃ B₀ L₀ : ℝ, 1 ≤ B₀ ∧ 2 ≤ L₀ ∧
      ∀ L X : ℝ, L₀ ≤ L → 0 < X → L ^ A₀ ≤ Real.log X / 3 →
        ∀ g f : ℕ → ℂ,
          UnitBoundedMultiplicative g → UnitBoundedMultiplicative f →
          (∀ p : ℕ, p.Prime → p ∉ completionPrimes L → f p = g p) →
          DistanceLowerBound g (X ^ (2 : ℕ)) ((2 * L) ^ (5 : ℕ))
            (24 * Real.log L) →
          ∀ x : ℝ, Real.sqrt X / 2 ≤ x → x ≤ 3 * X →
            ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ShortIntervalCondition B₀ L x η f := by
  obtain ⟨B₀, Lsi, hB₀, hLsi, hSI⟩ := distanceSI_of_mrt hMRT
  obtain ⟨Lgeom, hLgeom, hgeom⟩ := freeScaleGeometry A₀ hA₀
  refine ⟨B₀, max Lsi Lgeom, hB₀, hLsi.trans (le_max_left _ _), ?_⟩
  intro L X hL hX hscale
  have hgeometry := (hgeom L X ((le_max_right _ _).trans hL) hX hscale).1
  exact hSI L ((le_max_left _ _).trans hL) X hgeometry

#print axioms completionPrimeMass_bound
#print axioms distanceSI_of_mrt
#print axioms distanceSIOfScale_of_mrt

end
end LambertDigits.Correlation.Construction
