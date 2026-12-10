import LambertDigits.Certificates.BaileyCrandallPerturbation
import LambertDigits.Certificates.BasicData

/-! # The exact half-open interval in Corollary

Shifting by -E sends the zero cylinder exactly to [2-E,5/2-E).
The elementary bounds 3/2 < E < 2 rule out wrapping around zero.
All interval conventions are checked as set equalities.
-/

open Finset Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace LambertDigits.Certificates
open LambertDigits.Digits.Laws

noncomputable section

theorem erdosBorwein_two_bounds :
    (3 / 2 : ℝ) < LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 ∧
      LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 < 2 := by
  have hrem : 0 ≤ bcRemainder 4 := by
    unfold bcRemainder
    apply tsum_nonneg
    intro r
    have hp : (1 : ℝ) < 2 ^ (4 + r + 1) :=
      one_lt_pow₀ (by norm_num) (by omega)
    exact (one_div_pos.mpr (sub_pos.mpr hp)).le
  have hfour := eb_eq_partial_add_bcRemainder 4
  norm_num [Finset.sum_Icc_succ_top] at hfour
  have hone := eb_eq_partial_add_bcRemainder 1
  norm_num at hone
  have herr := (bcError_bounds (d := 1) (by decide)).1
  norm_num [bcError] at herr
  constructor <;> linarith

theorem baileyCrandall_interval_subset_unit :
    Set.Ico (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
      (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  have hb := erdosBorwein_two_bounds
  constructor <;> linarith [hx.1, hx.2]

theorem fract_add_mem_shifted_half_iff {a x : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract (a + x) ∈ Set.Ico a (a + 1 / 2) ↔ x ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  by_cases h : a + x < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith [hx.1], h⟩]
    simp only [Set.mem_Ico]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith [hx.1]
  · have hf : Int.fract (a + x) = a + x - 1 := by
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith [hx.2], 1, ?_⟩
      norm_num
    rw [hf]
    simp only [Set.mem_Ico]
    constructor <;> rintro ⟨h₀, h₁⟩ <;> exfalso <;> linarith [hx.2]

theorem bc_rotated_half_preimage :
    (fun z : UnitAddCircle => (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 : ℝ) + z) ⁻¹'
      circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) =
      circleCylinder 0 (1 / 2) := by
  let E : ℝ := LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2
  have hb := erdosBorwein_two_bounds
  have htwo : ((2 : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨2, by norm_num⟩
  have hshift : ((2 - E : ℝ) : UnitAddCircle) = (-E : ℝ) := by
    rw [AddCircle.coe_sub, htwo, zero_sub, AddCircle.coe_neg]
  ext z
  change circleRep ((-E : ℝ) + z) ∈ Set.Ico (2 - E) (5 / 2 - E) ↔
    circleRep z ∈ Set.Ico (0 : ℝ) (1 / 2)
  rw [← hshift, ← coe_circleRep z, ← AddCircle.coe_add, circleRep_coe]
  rw [show 5 / 2 - E = (2 - E) + 1 / 2 by ring]
  simp only [coe_circleRep]
  exact fract_add_mem_shifted_half_iff
    (by change 0 ≤ 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2; linarith [hb.2])
    (by change 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 ≤ 1 / 2; linarith [hb.1])
    (circleRep_mem z)

theorem bc_rotated_half_mass (ν : FiniteMeasure UnitAddCircle) :
    (rotatedCircleLaw (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) ν
      (circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) : ℝ) =
    (ν (circleCylinder 0 (1 / 2)) : ℝ) := by
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn, ← FiniteMeasure.measureReal_eq_coe_coeFn]
  change (((ν : Measure UnitAddCircle).map
    (fun z : UnitAddCircle => ((-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 : ℝ) : UnitAddCircle) + z))
      (circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))).toReal = _
  rw [Measure.map_apply (by fun_prop) (measurableSet_circleCylinder _ _),
    bc_rotated_half_preimage]
  rfl

def baileyCrandallCircleLaw : FiniteMeasure UnitAddCircle :=
  rotatedCircleLaw (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
    (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec))

instance baileyCrandallCircleLaw_nullSingletonClass :
    NullSingletonClass (baileyCrandallCircleLaw : Measure UnitAddCircle) := by
  letI : NullSingletonClass
      (finiteCirclePush (tauCircleLaw elementaryMarkDensity elementaryMarkDensity_spec) :
        Measure UnitAddCircle) :=
    circlePush_nullSingletonClass _ (tauCircleLaw_canonical_ae _ _)
  exact nullSingletonClass_rotatedCircleLaw _ _

theorem baileyCrandallCircleLaw_half_interval_mass :
    (baileyCrandallCircleLaw
      (circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) : ℝ) =
      pZeroErdosBorwein := by
  rw [baileyCrandallCircleLaw, bc_rotated_half_mass]
  exact finiteCirclePush_circleCylinder_real _ (tauCircleLaw_canonical_ae _ _) _ _

/-- The original paper sum, with a real upper summation bound. -/
def baileyCrandallIntervalFrequency (X : ℝ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
    (if baileyCrandall d ∈ Set.Ico
        (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) then (1 : ℝ) else 0) / d) /
    Real.log X

theorem baileyCrandallIntervalFrequency_eq_circle (X : ℝ) :
    baileyCrandallIntervalFrequency X =
      sequenceLogCircleFrequencyReal baileyCrandall
        (circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
          (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) X := by
  unfold baileyCrandallIntervalFrequency sequenceLogCircleFrequencyReal
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro d hd
  simp only [circleCylinder, Set.mem_preimage, circleRep_coe, baileyCrandall,
    Int.fract_fract]
  split_ifs <;> simp_all

theorem baileyCrandall_log_circle_limit
    (hT : hitLawTauLog elementaryMarkDensity) :
    Tendsto (sequenceLogCircleEmpirical baileyCrandall) atTop
      (𝓝 baileyCrandallCircleLaw) :=
  baileyCrandall_log_circle_limit_from_hit_law elementaryMarkDensity_spec hT

theorem baileyCrandall_interval_limit
    (hT : hitLawTauLog elementaryMarkDensity) :
    Tendsto baileyCrandallIntervalFrequency atTop (𝓝 pZeroErdosBorwein) := by
  have h := sequenceLogCircleFrequencyReal_tendsto baileyCrandall
    (baileyCrandall_log_circle_limit hT)
    (measure_frontier_circleCylinder_zero (baileyCrandallCircleLaw : Measure UnitAddCircle)
      (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
      (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
  rw [baileyCrandallCircleLaw_half_interval_mass] at h
  have heq : baileyCrandallIntervalFrequency =
      sequenceLogCircleFrequencyReal baileyCrandall
        (circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
          (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) :=
    funext baileyCrandallIntervalFrequency_eq_circle
  rw [heq]
  exact h

end
end LambertDigits.Certificates

#check @LambertDigits.Certificates.baileyCrandall_interval_limit
#print axioms LambertDigits.Certificates.baileyCrandall_interval_limit
