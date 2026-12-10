import LambertDigits.Pisot.Geometry.ParryFoundations
import LambertDigits.Pisot.Geometry.GreedyMeasurability
import LambertDigits.Pisot.Parry.Digits
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Measure bounds for the unchanged Parry formula

The index-zero term supplies restricted Lebesgue measure. Every other interval
in the defining series lies in the unit interval. The geometric sum therefore
gives upper and lower bounds for the normalized measure, without a Pisot
assumption and without assuming invariance or ergodicity of the beta map.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace LambertDigits.Pisot.Parry

/-- The sum of the weights in Parry's density formula. -/
def parryWeightSum (β : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((β ^ n)⁻¹)

theorem one_le_parryWeightSum (β : ℝ) : 1 ≤ parryWeightSum β := by
  simpa [parryWeightSum] using
    (ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal ((β ^ n)⁻¹)) 0)

theorem parryWeightSum_lt_top {β : ℝ} (hβ : 1 < β) :
    parryWeightSum β < ⊤ := by
  have hw : Summable (fun n : ℕ => (β ^ n)⁻¹) := by
    simpa only [one_div] using
      (summable_one_div_pow_of_le (m := β) (f := fun n => n) hβ
        (fun _ => le_rfl))
  exact hw.tsum_ofReal_lt_top

/-- Restricted Lebesgue measure is exactly the index-zero term of the raw
Parry measure. The conclusion holds even outside the valid base range. -/
theorem unitIntervalVolume_le_parryRawMeasure (β : ℝ) :
    volume.restrict (Set.Ico (0 : ℝ) 1) ≤ LambertDigits.Pisot.Geometry.parryRawMeasure β := by
  simpa [LambertDigits.Pisot.Geometry.parryRawMeasure] using
    (Measure.le_sum (fun n : ℕ =>
      ENNReal.ofReal ((β ^ n)⁻¹) •
        volume.restrict (Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1))) 0)

/-- All intervals in the Parry formula lie in the unit interval. -/
theorem parryRawMeasure_le_weightSum (β : ℝ) :
    LambertDigits.Pisot.Geometry.parryRawMeasure β ≤
      parryWeightSum β • volume.restrict (Set.Ico (0 : ℝ) 1) := by
  apply Measure.le_iff'.mpr
  intro s
  rw [LambertDigits.Pisot.Geometry.parryRawMeasure, Measure.sum_apply_of_countable,
    Measure.smul_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  calc
    (∑' n : ℕ, ENNReal.ofReal ((β ^ n)⁻¹) *
        volume.restrict (Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1)) s)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((β ^ n)⁻¹) *
          volume.restrict (Set.Ico (0 : ℝ) 1) s := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hsub : Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1) ⊆
          Set.Ico (0 : ℝ) 1 := by
        intro x hx
        exact ⟨hx.1, hx.2.trans_le (LambertDigits.Pisot.Geometry.betaMap_iterate_one_mem_Icc β n).2⟩
      exact mul_le_mul' le_rfl
        (Measure.le_iff'.mp (Measure.restrict_mono_set volume hsub) s)
    _ = _ := ENNReal.tsum_mul_right

theorem parryRawMeasure_univ_le_weightSum (β : ℝ) :
    LambertDigits.Pisot.Geometry.parryRawMeasure β Set.univ ≤ parryWeightSum β := by
  simpa [Measure.smul_apply, Measure.restrict_apply_univ] using
    (Measure.le_iff'.mp (parryRawMeasure_le_weightSum β) Set.univ)

/-- The normalized Parry measure is uniformly bounded above by a finite
multiple of restricted Lebesgue measure for every valid beta. -/
theorem parryMeasure_le_weightSum (β : ℝ) :
    LambertDigits.Pisot.Geometry.parryMeasure β ≤
      parryWeightSum β • volume.restrict (Set.Ico (0 : ℝ) 1) := by
  apply le_trans _ (parryRawMeasure_le_weightSum β)
  apply Measure.le_iff'.mpr
  intro s
  rw [LambertDigits.Pisot.Geometry.parryMeasure, Measure.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left'
    (ENNReal.inv_le_one.mpr (LambertDigits.Pisot.Geometry.one_le_parryRawMeasure_univ β))

/-- The reciprocal weight sum is a strictly positive uniform lower density
bound whenever the base is greater than one. -/
theorem inv_weightSum_smul_le_parryMeasure (β : ℝ) :
    (parryWeightSum β)⁻¹ • volume.restrict (Set.Ico (0 : ℝ) 1) ≤
      LambertDigits.Pisot.Geometry.parryMeasure β := by
  apply Measure.le_iff'.mpr
  intro s
  rw [LambertDigits.Pisot.Geometry.parryMeasure, Measure.smul_apply, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul'
    (ENNReal.inv_le_inv.mpr (parryRawMeasure_univ_le_weightSum β))
    (Measure.le_iff'.mp (unitIntervalVolume_le_parryRawMeasure β) s)

theorem parryMeasure_absolutelyContinuous_unitIntervalVolume (β : ℝ) :
    LambertDigits.Pisot.Geometry.parryMeasure β ≪ volume.restrict (Set.Ico (0 : ℝ) 1) :=
  Measure.absolutelyContinuous_of_le_smul (parryMeasure_le_weightSum β)

theorem unitIntervalVolume_absolutelyContinuous_parryMeasure
    {β : ℝ} (hβ : 1 < β) :
    volume.restrict (Set.Ico (0 : ℝ) 1) ≪ LambertDigits.Pisot.Geometry.parryMeasure β := by
  have hpos : (parryWeightSum β)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (parryWeightSum_lt_top hβ).ne
  exact (Measure.absolutelyContinuous_smul hpos).trans
    (inv_weightSum_smul_le_parryMeasure β).absolutelyContinuous

/-- The exact Parry measure and restricted Lebesgue measure have the same
null sets. No ergodic or invariant-measure claim is included. -/
theorem parryMeasure_null_iff {β : ℝ} (hβ : 1 < β) (s : Set ℝ) :
    LambertDigits.Pisot.Geometry.parryMeasure β s = 0 ↔
      volume.restrict (Set.Ico (0 : ℝ) 1) s = 0 :=
  ⟨fun hs => unitIntervalVolume_absolutelyContinuous_parryMeasure hβ hs,
    fun hs => parryMeasure_absolutelyContinuous_unitIntervalVolume β hs⟩

theorem parryMeasure_absolutelyContinuous_volume (β : ℝ) :
    LambertDigits.Pisot.Geometry.parryMeasure β ≪ volume :=
  (parryMeasure_absolutelyContinuous_unitIntervalVolume β).trans
    Measure.absolutelyContinuous_restrict

theorem ae_mem_unitInterval_parryMeasure (β : ℝ) :
    ∀ᵐ x ∂LambertDigits.Pisot.Geometry.parryMeasure β, x ∈ Set.Ico (0 : ℝ) 1 :=
  (parryMeasure_absolutelyContinuous_unitIntervalVolume β).ae_le
    (ae_restrict_mem measurableSet_Ico)

theorem parryMeasure_restrict_unitInterval (β : ℝ) :
    (LambertDigits.Pisot.Geometry.parryMeasure β).restrict (Set.Ico (0 : ℝ) 1) =
      LambertDigits.Pisot.Geometry.parryMeasure β :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_unitInterval_parryMeasure β)

theorem parryMeasure_unitInterval {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.parryMeasure β (Set.Ico (0 : ℝ) 1) = 1 := by
  rw [← Measure.restrict_apply_univ, parryMeasure_restrict_unitInterval,
    LambertDigits.Pisot.Geometry.parryMeasure_univ hβ]

theorem parryMeasure_singleton (β x : ℝ) :
    LambertDigits.Pisot.Geometry.parryMeasure β {x} = 0 :=
  parryMeasure_absolutelyContinuous_volume β (measure_singleton x)

/-- Translation carries the actual half-open interval restriction to its
translated restriction. This is an exact measure identity. -/
theorem map_add_restrict_Ico (c a : ℝ) :
    (volume.restrict (Set.Ico (0 : ℝ) a)).map (fun x => c + x) =
      volume.restrict (Set.Ico c (c + a)) := by
  have hpre : (fun x : ℝ => c + x) ⁻¹' Set.Ico c (c + a) =
      Set.Ico (0 : ℝ) a := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
  rw [← hpre, ← Measure.restrict_map (measurable_const_add c) measurableSet_Ico,
    map_add_left_eq_self]

/-- On a subinterval of the unit interval the fractional-part map is the
identity, including the case of an empty interval. -/
theorem map_fract_restrict_Ico_of_le_one {a : ℝ} (ha : a ≤ 1) :
    (volume.restrict (Set.Ico (0 : ℝ) a)).map Int.fract =
      volume.restrict (Set.Ico (0 : ℝ) a) := by
  calc
    _ = (volume.restrict (Set.Ico (0 : ℝ) a)).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Set.Ico (0 : ℝ) a) measurableSet_Ico] with x hx
      exact Int.fract_eq_self.mpr ⟨hx.1, hx.2.trans_le ha⟩
    _ = _ := Measure.map_id

/-- Integer translates have the same fractional-part pushforward. -/
theorem map_fract_restrict_Ico_nat_add (n : ℕ) (a : ℝ) :
    (volume.restrict (Set.Ico (n : ℝ) (n + a))).map Int.fract =
      (volume.restrict (Set.Ico (0 : ℝ) a)).map Int.fract := by
  rw [← map_add_restrict_Ico (n : ℝ) a,
    Measure.map_map measurable_fract (measurable_const_add (n : ℝ))]
  congr 1
  funext x
  exact Int.fract_natCast_add n x

/-- Each unit-length branch contributes precisely one copy of uniform
Lebesgue measure to the fractional-part pushforward. -/
theorem map_fract_restrict_Ico_nat (n : ℕ) :
    (volume.restrict (Set.Ico (0 : ℝ) n)).map Int.fract =
      (n : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Set.Ico (0 : ℝ) (n + 1) =
        Set.Ico (0 : ℝ) n ∪ Set.Ico (n : ℝ) (n + 1) :=
      (Set.Ico_union_Ico_eq_Ico (Nat.cast_nonneg n) (by linarith)).symm
    rw [Nat.cast_succ, hsplit,
      Measure.restrict_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Measure.map_add _ _ measurable_fract, ih,
      map_fract_restrict_Ico_nat_add,
      map_fract_restrict_Ico_of_le_one le_rfl]
    simp only [Nat.cast_succ, add_smul, one_smul]

/-- A final incomplete branch contributes its own interval restriction. -/
theorem map_fract_restrict_Ico_nat_add_of_mem_unitInterval
    (n : ℕ) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (volume.restrict (Set.Ico (0 : ℝ) (n + a))).map Int.fract =
      (n : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) 1) +
        volume.restrict (Set.Ico (0 : ℝ) a) := by
  have hsplit : Set.Ico (0 : ℝ) (n + a) =
      Set.Ico (0 : ℝ) n ∪ Set.Ico (n : ℝ) (n + a) :=
    (Set.Ico_union_Ico_eq_Ico (Nat.cast_nonneg n) (by linarith)).symm
  rw [hsplit, Measure.restrict_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
    Measure.map_add _ _ measurable_fract, map_fract_restrict_Ico_nat,
    map_fract_restrict_Ico_nat_add, map_fract_restrict_Ico_of_le_one ha₁]

/-- The pushforward by the fractional-part map, for an arbitrary nonnegative
interval endpoint, is a finite full-branch contribution and one last branch. -/
theorem map_fract_restrict_Ico {a : ℝ} (ha : 0 ≤ a) :
    (volume.restrict (Set.Ico (0 : ℝ) a)).map Int.fract =
      (⌊a⌋₊ : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) 1) +
        volume.restrict (Set.Ico (0 : ℝ) (Int.fract a)) := by
  have heq : (⌊a⌋₊ : ℝ) + Int.fract a = a := by
    rw [natCast_floor_eq_intCast_floor ha, Int.floor_add_fract]
  simpa only [heq] using
    map_fract_restrict_Ico_nat_add_of_mem_unitInterval ⌊a⌋₊
      (Int.fract_nonneg a) (Int.fract_lt_one a).le

/-- Rescaling a half-open interval before applying fractional part gives the
exact one-step transfer formula needed for Parry invariance. -/
theorem map_betaMap_restrict_Ico {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a) :
    (volume.restrict (Set.Ico (0 : ℝ) a)).map (LambertDigits.Pisot.Geometry.betaMap β) =
      ENNReal.ofReal β⁻¹ •
        ((⌊β * a⌋₊ : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) 1) +
          volume.restrict (Set.Ico (0 : ℝ) (LambertDigits.Pisot.Geometry.betaMap β a))) := by
  have hpre : (fun x : ℝ => β * x) ⁻¹' Set.Ico (0 : ℝ) (β * a) =
      Set.Ico (0 : ℝ) a := by
    rw [Set.preimage_const_mul_Ico₀ _ _ hβ]
    simp only [zero_div, mul_div_cancel_left₀ a hβ.ne']
  have hscale : (volume.restrict (Set.Ico (0 : ℝ) a)).map (fun x => β * x) =
      ENNReal.ofReal β⁻¹ • volume.restrict (Set.Ico (0 : ℝ) (β * a)) := by
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul β) measurableSet_Ico,
      Real.map_volume_mul_left hβ.ne', Measure.restrict_smul,
      abs_of_pos (inv_pos.mpr hβ)]
  change (volume.restrict (Set.Ico (0 : ℝ) a)).map
    (Int.fract ∘ fun x => β * x) = _
  rw [← Measure.map_map measurable_fract (measurable_const_mul β), hscale,
    Measure.map_smul _ measurable_fract.aemeasurable, map_fract_restrict_Ico (mul_nonneg hβ.le ha)]
  rfl

/-- The full-branch coefficients in the transfer formula sum to one. This
is precisely the proved digit expansion of the endpoint `1`. -/
theorem parry_digit_weight_sum {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ, ENNReal.ofReal ((β ^ (n + 1))⁻¹) *
      (LambertDigits.Pisot.Geometry.greedyDigit β 1 n : ℝ≥0∞)) = 1 := by
  have hβ₀ : 0 < β := lt_trans zero_lt_one hβ
  have hs := hasSum_greedyDigit hβ
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal
        ((LambertDigits.Pisot.Geometry.greedyDigit β 1 n : ℝ) / β ^ (n + 1)) := by
      apply tsum_congr
      intro n
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, mul_comm]
    _ = ENNReal.ofReal (∑' n : ℕ,
        (LambertDigits.Pisot.Geometry.greedyDigit β 1 n : ℝ) / β ^ (n + 1)) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun n => div_nonneg (Nat.cast_nonneg _) (pow_pos hβ₀ (n + 1)).le)
        hs.summable).symm
    _ = 1 := by rw [hs.tsum_eq]; simp

/-- Parry's unnormalized measure is invariant under the actual beta map.
The proof uses the interval transfer formula and the endpoint digit identity,
without any ergodic or symbolic-dynamics assumption. -/
theorem map_parryRawMeasure_betaMap {β : ℝ} (hβ : 1 < β) :
    (LambertDigits.Pisot.Geometry.parryRawMeasure β).map (LambertDigits.Pisot.Geometry.betaMap β) =
      LambertDigits.Pisot.Geometry.parryRawMeasure β := by
  have hβ₀ : 0 < β := lt_trans zero_lt_one hβ
  let w : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((β ^ n)⁻¹)
  let ν : ℕ → Measure ℝ := fun n =>
    volume.restrict (Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1))
  have hwstep (n : ℕ) : w n * ENNReal.ofReal β⁻¹ = w (n + 1) := by
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hβ₀ n).le)]
    simp only [pow_succ, mul_inv_rev, mul_comm]
  have hterm (n : ℕ) :
      (w n • ν n).map (LambertDigits.Pisot.Geometry.betaMap β) =
        w (n + 1) •
          ((LambertDigits.Pisot.Geometry.greedyDigit β 1 n : ℝ≥0∞) • ν 0 + ν (n + 1)) := by
    dsimp only [ν]
    rw [Measure.map_smul _ (LambertDigits.Pisot.Geometry.measurable_betaMap β).aemeasurable,
      map_betaMap_restrict_Ico hβ₀ (LambertDigits.Pisot.Geometry.betaMap_iterate_one_mem_Icc β n).1,
      smul_smul, hwstep n, Function.iterate_succ_apply']
    rfl
  change (Measure.sum (fun n => w n • ν n)).map (LambertDigits.Pisot.Geometry.betaMap β) =
    Measure.sum (fun n => w n • ν n)
  rw [Measure.map_sum (LambertDigits.Pisot.Geometry.measurable_betaMap β).aemeasurable]
  apply Measure.ext
  intro s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  simp only [hterm, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_add,
    ← mul_assoc]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
  have hcoef : (∑' n : ℕ, w (n + 1) *
      (LambertDigits.Pisot.Geometry.greedyDigit β 1 n : ℝ≥0∞)) = 1 :=
    parry_digit_weight_sum hβ
  rw [hcoef, one_mul]
  simpa only [w, pow_zero, inv_one, ENNReal.ofReal_one, one_mul] using
    (tsum_eq_zero_add' (f := fun n : ℕ => w n * ν n s) ENNReal.summable).symm

/-- Normalizing the actual raw Parry formula preserves invariance. -/
theorem map_parryMeasure_betaMap {β : ℝ} (hβ : 1 < β) :
    (LambertDigits.Pisot.Geometry.parryMeasure β).map (LambertDigits.Pisot.Geometry.betaMap β) =
      LambertDigits.Pisot.Geometry.parryMeasure β := by
  rw [LambertDigits.Pisot.Geometry.parryMeasure, Measure.map_smul _ (LambertDigits.Pisot.Geometry.measurable_betaMap β).aemeasurable, map_parryRawMeasure_betaMap hβ]

/-- The actual beta transformation preserves the actual normalized Parry
probability measure for every real base greater than one. -/
theorem parryMeasure_measurePreserving {β : ℝ} (hβ : 1 < β) :
    MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β)
      (LambertDigits.Pisot.Geometry.parryMeasure β) (LambertDigits.Pisot.Geometry.parryMeasure β) :=
  ⟨LambertDigits.Pisot.Geometry.measurable_betaMap β, map_parryMeasure_betaMap hβ⟩

/-- The discontinuities of the beta map lie in a countable arithmetic set.
Consequently the map is continuous almost everywhere for any measure
absolutely continuous with respect to Lebesgue measure. -/
theorem ae_continuousAt_betaMap_of_absolutelyContinuous
    {β : ℝ} (hβ : β ≠ 0) {μ : Measure ℝ} (hμ : μ ≪ volume) :
    ∀ᵐ x ∂μ, ContinuousAt (LambertDigits.Pisot.Geometry.betaMap β) x := by
  have hcount : (Set.range (fun z : ℤ => (z : ℝ) / β)).Countable :=
    Set.countable_range _
  filter_upwards [hμ.ae_le (hcount.ae_notMem volume)] with x hx
  apply (continuousAt_fract ?_).comp (continuousAt_const.mul continuousAt_id)
  intro heq
  change β * x = (⌊β * x⌋ : ℝ) at heq
  apply hx
  refine ⟨⌊β * x⌋, ?_⟩
  change (⌊β * x⌋ : ℝ) / β = x
  rw [← heq]
  exact mul_div_cancel_left₀ x hβ

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.parryMeasure_le_weightSum
#print axioms LambertDigits.Pisot.Parry.inv_weightSum_smul_le_parryMeasure
#print axioms LambertDigits.Pisot.Parry.parryMeasure_null_iff
#print axioms LambertDigits.Pisot.Parry.parryMeasure_unitInterval
#print axioms LambertDigits.Pisot.Parry.parryMeasure_singleton
#print axioms LambertDigits.Pisot.Parry.map_fract_restrict_Ico
#print axioms LambertDigits.Pisot.Parry.map_betaMap_restrict_Ico
#print axioms LambertDigits.Pisot.Parry.parryMeasure_measurePreserving
#print axioms LambertDigits.Pisot.Parry.ae_continuousAt_betaMap_of_absolutelyContinuous
