import LambertDigits.Rates.Pisot.ParryGibbs
import LambertDigits.Rates.Pisot.ParryMixing
import LambertDigits.Rates.Pisot.WordPrefix

/-! # Literal Parry bounds for the Pisot rate

`lem:parry-mixing`: both Gibbs bounds, the corrected mixing
prefactor, and positivity of every word occurring in a greedy orbit.
-/

noncomputable section
open Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Pisot
open scoped Classical ENNReal
namespace LambertDigits.Pisot.Rates

/-- `lem:parry-mixing`: the density majorant is the literal geometric sum.
-/
theorem parryWeightSum_toReal {β : ℝ} (hβ : 1 < β) :
    (parryWeightSum β).toReal = (1 - β⁻¹)⁻¹ := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hi : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hn : ‖β⁻¹‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]; exact hi
  have hs : HasSum (fun n : ℕ => (β ^ n)⁻¹) (1 - β⁻¹)⁻¹ := by
    simpa only [inv_pow] using hasSum_geometric_of_norm_lt_one hn
  have he := ENNReal.ofReal_tsum_of_nonneg
    (fun n : ℕ => inv_nonneg.mpr (pow_nonneg hb.le n)) hs.summable
  rw [hs.tsum_eq] at he
  change (∑' n : ℕ, ENNReal.ofReal ((β ^ n)⁻¹)).toReal = _
  rw [← he, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hi.le))]

/-- `lem:parry-mixing`: the printed upper Gibbs bound holds for every word.
-/
theorem parry_gibbs_upper {β : ℝ} (hβ : 1 < β) (r : ℕ) (w : Fin r → ℕ) :
    (parryMeasure β).real (greedyCylinder β r w) ≤
      (β ^ r)⁻¹ / (1 - β⁻¹) := by
  have hh := parry_greedyCylinder_mass_upper hβ r w
  rw [parryWeightSum_toReal hβ] at hh
  simpa only [div_eq_mul_inv, mul_comm] using hh

/-- `lem:parry-mixing`: positive mass is equivalent to an actually nonempty cylinder.
-/
theorem parry_cylinder_positive_iff {β : ℝ} (hβ : IsPisot β)
    (r : ℕ) (w : Fin r → ℕ) :
    0 < (parryMeasure β).real (greedyCylinder β r w) ↔
      (greedyCylinder β r w).Nonempty := by
  constructor
  · intro hm
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hm
    exact (lt_irrefl (0 : ℝ)) hm
  · exact greedyCylinder_mass_pos hβ w

/-- `lem:parry-mixing`: every word at every position of an actual greedy orbit has positive mass.
-/
theorem occurring_greedy_word_mass_pos {β x : ℝ} (hβ : IsPisot β)
    (hx : x ∈ Ico (0 : ℝ) 1) (r n : ℕ) :
    0 < (parryMeasure β).real (greedyCylinder β r (greedyWord β x r n)) := by
  apply greedyCylinder_mass_pos hβ
  refine ⟨(betaMap β)^[n] x, betaMap_iterate_mem_Ico β hx n, ?_⟩
  simp only [greedyWord_iterate, Nat.zero_add]

/-- `lem:parry-mixing`: the actual finite-presentation constants give both Gibbs
bounds, relative mixing for every measurable future event, and all occurrence masses.
-/
theorem parry_reference_bounds {β : ℝ} (hβ : IsPisot β) :
    ∃ c C θ : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      (∀ r : ℕ, ∀ w : Fin r → ℕ,
        0 < (parryMeasure β).real (greedyCylinder β r w) →
        c / β ^ r ≤ (parryMeasure β).real (greedyCylinder β r w) ∧
        (parryMeasure β).real (greedyCylinder β r w) ≤ (β ^ r)⁻¹ / (1 - β⁻¹)) ∧
      (∀ r : ℕ, ∀ w : Fin r → ℕ, ∀ g : ℕ, ∀ F : Set ℝ, MeasurableSet F →
        (parryMeasure β).real (greedyCylinder β r w ∩ (betaMap β)^[r+g] ⁻¹' F) ≤
          (1 + C * θ ^ g) * (parryMeasure β).real (greedyCylinder β r w) *
            (parryMeasure β).real ((betaMap β)^[r+g] ⁻¹' F)) ∧
      (∀ x ∈ Ico (0 : ℝ) 1, ∀ r n : ℕ,
        0 < (parryMeasure β).real (greedyCylinder β r (greedyWord β x r n))) := by
  refine ⟨gibbsConstant hβ, parryMixingConstant hβ, parryMixingRate hβ,
    gibbsConstant_pos hβ, parryMixingConstant_ge_one hβ,
    (parryMixingRate_bounds hβ).1, (parryMixingRate_bounds hβ).2, ?_, ?_, ?_⟩
  · intro r w hw
    exact ⟨parry_gibbs_lower hβ w ((parry_cylinder_positive_iff hβ r w).mp hw),
      parry_gibbs_upper hβ.1 r w⟩
  · intro r w g F hF
    exact greedyCylinder_future_upper hβ w g hF
  · intro x hx r n
    exact occurring_greedy_word_mass_pos hβ hx r n

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.parryWeightSum_toReal
#print axioms LambertDigits.Pisot.Rates.parry_gibbs_upper
#print axioms LambertDigits.Pisot.Rates.parry_cylinder_positive_iff
#print axioms LambertDigits.Pisot.Rates.occurring_greedy_word_mass_pos
#print axioms LambertDigits.Pisot.Rates.parry_reference_bounds
