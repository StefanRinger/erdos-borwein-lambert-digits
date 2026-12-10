import LambertDigits.NumberFields.Galois.ResonanceEmptyCoupling
import LambertDigits.NumberFields.Galois.ResonanceHitsBound
import LambertDigits.NumberFields.Galois.ResonanceExpectation

/-! the actual merged support loss is paid by original missing incidences.
Provenance: list-weight identification copied from
LambertDigits.NumberFields.Galois/ResonanceEmptyIntensity.lean, list_card_le_sources; the full finite
loss uses the existing weighted_injection_loss. The source-fibre summation
and integration proof structures follow LambertDigits.NumberFields.Galois/ResonanceFTarget.lean,
path_weighted_loss and model_weighted_loss, with support weights in [0,1].
The original sources, choices, and weights remain unchanged.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-merged-mean (Equation B.49), merging physical subcells
preserves each unfiltered source list cardinality. -/
theorem mergedSourceListCardEq (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    (sourceList d r C Y η good s i y).card =
      (PartiallyActiveField.sourceList d r C Y η good s i y).card := by
  have hl := EmptyLists.card_list (t := t) (ds := words Y η) hr
    (fun _ ha => dilations_pos ha)
    (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    s.val (PartiallyActiveField.kappa d Y s) (retained Y good s) i.val y
  have hu := LambertDigits.Certificates.PureDirectLists.card_list r 1 (words Y η)
    (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    s.val (PartiallyActiveField.kappa d Y s) (retained Y good s) i.val (t * y)
  exact hl.trans hu.symm

/-- Paper: eq:arith-merged-mean (Equation B.49), support filtering loses
only source incidences whose unfiltered landings are missing. -/
theorem mergedListSupportLoss (r C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    let q := ∑ dj ∈ shiftIncidences (words Y η)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val, sourceWeight d Y s dj
    let z := ((ListFilter.list (sourceList d r C Y η good)
      (keepSupport d C Y η) s i y).card : ℝ)
    0 ≤ q - z ∧ q - z ≤
      ((shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val i.val).card : ℝ) - (sourceList d r C Y η good s i y).card := by
  dsimp only
  have hh := PureLists.weighted_injection_loss (sourceList d r C Y η good s i y)
    (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val)
    (sourcePreimage C Y η s i) (sourcePreimage_injOn d r C Y η good s i y)
    (fun _ ha => sourcePreimage_mem d r C Y η good s i y ha)
    (sourceWeight d Y s) (by norm_num : (0 : ℝ) < 1)
    (fun dj _ => (sourceWeight_bounds d Y s dj).1)
    (fun dj _ => (sourceWeight_bounds d Y s dj).2)
  have hz : ((ListFilter.list (sourceList d r C Y η good)
      (keepSupport d C Y η) s i y).card : ℝ) =
      ∑ a ∈ sourceList d r C Y η good s i y,
        sourceWeight d Y s (sourcePreimage C Y η s i a) := by
    calc
      _ = ∑ _a ∈ ListFilter.list (sourceList d r C Y η good)
          (keepSupport d C Y η) s i y, (1 : ℝ) := by simp
      _ = _ := by
        rw [ListFilter.list, Finset.sum_filter]
        exact Finset.sum_congr rfl
          (fun a ha => support_sourceWeight d r C Y η good s i y ha)
  rw [hz]
  simpa only [one_mul] using hh

/-- Paper: eq:arith-merged-mean (Equation B.49), the full-path support
loss is bounded by the original unmarked missing-incidence count. -/
theorem mergedPathSupportLoss (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) :
    0 ≤ sourceWeightSum d C Y η s - hitsSum (markedPath d r C Y η good s ys) ∧
    sourceWeightSum d C Y η s - hitsSum (markedPath d r C Y η good s ys) ≤
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) -
        hitsSum (fun i => PartiallyActiveField.sourceList d r C Y η good s i (ys i)) := by
  have hsource : (∑ i : Fin (k C Y), ∑ dj ∈ shiftIncidences (words Y η)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val, sourceWeight d Y s dj) =
      sourceWeightSum d C Y η s := by
    apply LambertDigits.Poisson.Hits.sum_fin_source_fibers_weighted
    intro dj hdj
    obtain ⟨ha, hj⟩ := mem_product.mp hdj
    exact (source_shift_lt (dilations_pos ha) (dilations_le ha)
      (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
  have hcount : (∑ i : Fin (k C Y),
      ((shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val i.val).card : ℝ)) = LambertDigits.Additive.Model.TameParameters.I C Y η := by
    have hh := sum_fin_source_fibers
      (incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)) s.val (k C Y)
      (fun dj hdj => (source_shift_lt (dilations_pos (mem_product.mp hdj).1)
        (dilations_le (mem_product.mp hdj).1)
        (mem_Icc.mp (mem_product.mp hdj).2).2 s.val).trans_le (Nat.le_succ _))
    rw [card_incidences] at hh
    exact_mod_cast hh
  have h0 := sum_nonneg (s := univ)
    (fun i _ => (mergedListSupportLoss d r C Y η good s i (ys i)).1)
  have h1 := sum_le_sum (s := univ)
    (fun i _ => (mergedListSupportLoss d r C Y η good s i (ys i)).2)
  simp only [sum_sub_distrib, hsource, hcount] at h0 h1
  have hcards : (∑ i : Fin (k C Y), ((sourceList d r C Y η good s i (ys i)).card : ℝ)) =
      ∑ i : Fin (k C Y), ((PartiallyActiveField.sourceList d r C Y η good s i (ys i)).card : ℝ) :=
    sum_congr rfl (fun i _ => by rw [mergedSourceListCardEq d r C hr Y η good s i (ys i)])
  rw [hcards] at h1
  simpa only [markedPath, hitsSum, Nat.cast_sum] using And.intro h0 h1

/-- Paper: eq:arith-merged-mean (Equation B.49), the source support mass
is bounded by the unchanged incidence count. -/
theorem mergedSupportSourceWeightSumLe (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    sourceWeightSum d C Y η s ≤ LambertDigits.Additive.Model.TameParameters.I C Y η := by
  calc
    _ ≤ ∑ _dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y), (1 : ℝ) :=
      sum_le_sum (fun dj _ => (sourceWeight_bounds d Y s dj).2)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one, card_incidences,
        LambertDigits.Additive.Model.TameParameters.I, M, Nat.cast_mul]

/-- Paper: eq:arith-merged-mean (Equation B.49), integration preserves
the support-loss bound under the original joint source coupling. -/
theorem mergedCoupledSupportLoss (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (K : ActiveSourceModel.Coupling d.factors.P₀ C Y s) :
    0 ≤ sourceWeightSum d C Y η s - K.law.mean
      (fun nz => hitsSum (coupledPath d r C Y η good s nz)) ∧
    sourceWeightSum d C Y η s - K.law.mean
      (fun nz => hitsSum (coupledPath d r C Y η good s nz)) ≤
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) - K.law.mean
        (fun nz => hitsSum (PartiallyActiveField.modelPath d r C Y η good s nz)) := by
  have hW := K.law.mean_summable_of_bound
    (fun nz => hitsSum (coupledPath d r C Y η good s nz))
    (LambertDigits.Additive.Model.TameParameters.I C Y η)
    (fun nz => hits_sum_nonneg _)
    (fun nz => by
      have hh := path_card_le_sources d r C Y η good s
        (ActiveSourceModel.readPath (P₀ := d.factors.P₀)
          (fun i => read C Y η good s i.val) nz)
      apply (show hitsSum (coupledPath d r C Y η good s nz) ≤
          sourceWeightSum d C Y η s from by
        simpa only [coupledPath, hitsSum, Nat.cast_sum] using hh).trans
      exact mergedSupportSourceWeightSumLe d C Y η s)
  have hT := K.law.mean_summable_of_bound
    (fun nz => hitsSum (PartiallyActiveField.modelPath d r C Y η good s nz))
    (LambertDigits.Additive.Model.TameParameters.I C Y η)
    (fun nz => hits_sum_nonneg _)
    (fun nz => PartiallyActiveField.path_hits_le d r C Y η good s _)
  have hh := mean_weighted_loss K.law
    (fun nz => hitsSum (coupledPath d r C Y η good s nz))
    (fun nz => hitsSum (PartiallyActiveField.modelPath d r C Y η good s nz))
    (sourceWeightSum d C Y η s) (LambertDigits.Additive.Model.TameParameters.I C Y η) 1 hW hT
    (fun nz => by
      have hmodel : PartiallyActiveField.modelPath d r C Y η good s nz =
          fun i => PartiallyActiveField.sourceList d r C Y η good s i
            (ActiveSourceModel.readPath (P₀ := d.factors.P₀)
              (fun i => read C Y η good s i.val) nz i) := rfl
      rw [hmodel, one_mul]
      exact mergedPathSupportLoss d r C hr Y η good s
        (ActiveSourceModel.readPath (P₀ := d.factors.P₀)
          (fun i => read C Y η good s i.val) nz))
  simpa only [one_mul] using hh

#print axioms mergedSourceListCardEq
#print axioms mergedListSupportLoss
#print axioms mergedPathSupportLoss
#print axioms mergedSupportSourceWeightSumLe
#print axioms mergedCoupledSupportLoss
end LambertDigits.Foundations.Analytic
