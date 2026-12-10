import LambertDigits.Pisot.Rates.OrbitSearch
import LambertDigits.Pisot.Rates.PeriodicSeries
import LambertDigits.Pisot.Rates.ParryBounds

/-! # Exact finite formulas for Parry data

`lem:parry-mixing`: after one exact endpoint repetition, all
stationary masses are finite rational expressions in endpoint values
and beta powers. The mixing power is obtained by a terminating search.
-/

noncomputable section
open Finset Set Real MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Pisot
open scoped Classical ENNReal
namespace LambertDigits.Pisot.Rates

/-- A weighted observation of the true endpoint orbit. -/
def endpointSeriesTerm (β : ℝ) (G : ℝ → ℝ) (n : ℕ) : ℝ :=
  (β ^ n)⁻¹ * G ((betaMap β)^[n] 1)

/-- The finite expression obtained from an endpoint preperiod and period. -/
def finiteEndpointSeries (β : ℝ) (G : ℝ → ℝ) (j l : ℕ) : ℝ :=
  (∑ n ∈ range j, endpointSeriesTerm β G n) +
    (∑ n ∈ range l, endpointSeriesTerm β G (j+n)) / (1 - (β ^ l)⁻¹)

/-- Every observation between zero and one has a summable weighted endpoint series. -/
theorem endpointSeriesTerm_summable {β : ℝ} (hβ : 1 < β) (G : ℝ → ℝ)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G t ∧ G t ≤ 1) :
    Summable (endpointSeriesTerm β G) := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hs : Summable (fun n : ℕ => (β ^ n)⁻¹) := by
    simpa only [one_div] using summable_one_div_pow_of_le (m := β) (f := fun n => n)
      hβ (fun _ => le_rfl)
  apply Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hb.le n)) (hG _ (betaMap_iterate_one_mem_Icc β n)).1) _ hs
  intro n
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hb.le n))
    (hG _ (betaMap_iterate_one_mem_Icc β n)).2

/-- An exact endpoint repetition reduces every bounded observation to a finite expression. -/
theorem endpointSeries_eq_finite {β : ℝ} (hβ : 1 < β) (G : ℝ → ℝ)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G t ∧ G t ≤ 1)
    {j l : ℕ} (hl : 0 < l)
    (he : (betaMap β)^[j+l] (1 : ℝ) = (betaMap β)^[j] 1) :
    ∑' n, endpointSeriesTerm β G n = finiteEndpointSeries β G j l := by
  apply tsum_of_eventually_geometric_shift _ _ j l (endpointSeriesTerm_summable hβ G hG)
  · intro n
    unfold endpointSeriesTerm
    rw [endpoint_periodic_after_repeat he n, pow_add, mul_inv_rev]
    ring
  · exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hβ hl.ne')).ne

/-- The raw Parry normalizer is exactly the endpoint series for the identity observation. -/
theorem parryNormalizer_eq_endpointSeries {β : ℝ} (hβ : 1 < β) :
    (parryRawMeasure β Set.univ).toReal = ∑' n, endpointSeriesTerm β id n := by
  have hb : 0 < β := zero_lt_one.trans hβ
  have hn : ∀ n : ℕ, 0 ≤ endpointSeriesTerm β id n := fun n =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hb.le n)) (betaMap_iterate_one_mem_Icc β n).1
  have hs := endpointSeriesTerm_summable hβ id (fun _ ht => ht)
  have he : parryRawMeasure β Set.univ =
      ∑' n, ENNReal.ofReal (endpointSeriesTerm β id n) := by
    rw [parryRawMeasure, Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro n
    rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico]
    simp only [sub_zero, smul_eq_mul, endpointSeriesTerm, id_eq]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hb.le n))]
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg hn hs, ENNReal.toReal_ofReal (tsum_nonneg hn)]

/-- The raw density at an actual partition cell is an endpoint indicator series. -/
theorem cellRawDensity_eq_endpointSeries {β : ℝ} (hβ : IsPisot β)
    (i : (pisotPartition hβ).Cell) :
    (cellRawDensity hβ i).toReal =
      ∑' n, endpointSeriesTerm β (fun t => if (pisotPartition hβ).right i ≤ t then 1 else 0) n := by
  let G : ℝ → ℝ := fun t => if (pisotPartition hβ).right i ≤ t then 1 else 0
  have hG : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ G t ∧ G t ≤ 1 := by
    intro t ht
    simp only [G]
    split_ifs <;> norm_num
  have hb : 0 < β := zero_lt_one.trans hβ.1
  have hn : ∀ n : ℕ, 0 ≤ endpointSeriesTerm β G n := fun n =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hb.le n)) (hG _ (betaMap_iterate_one_mem_Icc β n)).1
  have hs := endpointSeriesTerm_summable hβ.1 G hG
  have he : cellRawDensity hβ i = ∑' n, ENNReal.ofReal (endpointSeriesTerm β G n) := by
    unfold cellRawDensity
    apply tsum_congr
    intro n
    simp only [endpointSeriesTerm, G]
    split_ifs <;> simp
  change (cellRawDensity hβ i).toReal = ∑' n, endpointSeriesTerm β G n
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg hn hs, ENNReal.toReal_ofReal (tsum_nonneg hn)]

/-- `lem:parry-mixing`: each actual stationary mass has the exact finite orbit formula.
-/
theorem stationaryMass_eq_finite {β : ℝ} (hβ : IsPisot β)
    {j l : ℕ} (hl : 0 < l)
    (he : (betaMap β)^[j+l] (1 : ℝ) = (betaMap β)^[j] 1)
    (i : (pisotPartition hβ).Cell) :
    stationaryMass hβ i =
      (finiteEndpointSeries β id j l)⁻¹ *
        finiteEndpointSeries β (fun t => if (pisotPartition hβ).right i ≤ t then 1 else 0) j l *
          cellLength hβ i := by
  rw [stationaryMass_eq_density_length, cellDensity, ENNReal.toReal_mul, ENNReal.toReal_inv,
    parryNormalizer_eq_endpointSeries hβ.1, cellRawDensity_eq_endpointSeries hβ]
  rw [endpointSeries_eq_finite hβ.1 id (fun _ ht => ht) hl he]
  rw [endpointSeries_eq_finite hβ.1 _ (by intro t ht; split_ifs <;> norm_num) hl he]

/-- The least positive matrix power whose entries are all strictly positive. -/
def positiveTransitionPower {β : ℝ} (hβ : IsPisot β) : ℕ :=
  Nat.find (transitionMatrix_primitive hβ)

/-- `lem:parry-mixing`: the exact finite matrix search always terminates.
-/
theorem positiveTransitionPower_spec {β : ℝ} (hβ : IsPisot β) :
    1 ≤ positiveTransitionPower hβ ∧
      ∀ i j, 0 < (transitionMatrix hβ ^ positiveTransitionPower hβ) i j :=
  Nat.find_spec (transitionMatrix_primitive hβ)

/-- Minimality of the positive-power search is certified, not postulated. -/
theorem positiveTransitionPower_minimal {β : ℝ} (hβ : IsPisot β) {m : ℕ}
    (hm : m < positiveTransitionPower hβ) :
    ¬ (1 ≤ m ∧ ∀ i j, 0 < (transitionMatrix hβ ^ m) i j) :=
  Nat.find_min (transitionMatrix_primitive hβ) hm

end LambertDigits.Pisot.Rates

#print axioms LambertDigits.Pisot.Rates.endpointSeriesTerm_summable
#print axioms LambertDigits.Pisot.Rates.endpointSeries_eq_finite
#print axioms LambertDigits.Pisot.Rates.parryNormalizer_eq_endpointSeries
#print axioms LambertDigits.Pisot.Rates.cellRawDensity_eq_endpointSeries
#print axioms LambertDigits.Pisot.Rates.stationaryMass_eq_finite
#print axioms LambertDigits.Pisot.Rates.positiveTransitionPower_spec
#print axioms LambertDigits.Pisot.Rates.positiveTransitionPower_minimal
