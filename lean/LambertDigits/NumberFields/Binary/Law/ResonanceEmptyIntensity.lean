import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyField
import LambertDigits.NumberFields.Binary.Law.ResonanceTargets

/-! # The upper intensity of the actual empty-cell field is the support density -/

noncomputable section
open LambertDigits.NumberFields.Galois
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def sourceWeight (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) : ℝ :=
  if d.unitMark (smallPartial Y s (sourceShift dj.1 s.val dj.2) / dj.1) ≠ 0 then 1 else 0

theorem sourceWeight_bounds (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ × ℕ) :
    0 ≤ sourceWeight d Y s dj ∧ sourceWeight d Y s dj ≤ 1 := by
  unfold sourceWeight
  split_ifs <;> constructor <;> norm_num

def sourcePreimage (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y))
    (a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) : ℕ × ℕ :=
  PureLists.rawSource s.val i.val (wholeCell C Y η a)

theorem sourceList_mem_iff_raw (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ)
    (a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) :
    a ∈ sourceList d r C Y η good s i y ↔
      wholeCell C Y η a ∈ EmptyLists.rawList r t (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val (PartiallyActiveField.kappa d Y s) (retained Y good s) i.val y :=
  mem_encode_list_iff _ _

theorem sourcePreimage_mem (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ)
    {a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)}
    (ha : a ∈ sourceList d r C Y η good s i y) :
    sourcePreimage C Y η s i a ∈
      shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val := by
  obtain ⟨z, hz, _⟩ := EmptyLists.mem_rawList_iff.mp
    ((sourceList_mem_iff_raw d r C Y η good s i y a).mp ha)
  simpa only [sourcePreimage, PureLists.rawSource, wholeCell, words] using
    (PureLists.rawSource_mem (fun _ h => dilations_pos h) hz)

theorem sourcePreimage_injOn (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    Set.InjOn (sourcePreimage C Y η s i) (sourceList d r C Y η good s i y) := by
  intro a ha b hb hab
  have hfst : (wholeCell C Y η a).1 = (wholeCell C Y η b).1 := by
    simpa only [sourcePreimage, PureLists.rawSource] using congrArg Prod.fst hab
  have haraw := (sourceList_mem_iff_raw d r C Y η good s i y a).mp ha
  have hbraw := (sourceList_mem_iff_raw d r C Y η good s i y b).mp hb
  have hb' : ((wholeCell C Y η a).1, (wholeCell C Y η b).2) ∈
      EmptyLists.rawList r t (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val
        (PartiallyActiveField.kappa d Y s) (retained Y good s) i.val y := by
    simpa only [hfst, Prod.mk.eta] using hbraw
  have hsnd := EmptyLists.one_cell_per_word (fun _ h => dilations_pos h) haraw hb'
  apply (cellsEncoding (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)).symm.injective
  exact Subtype.ext (Prod.ext hfst hsnd)

theorem support_sourceWeight (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ)
    {a : Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)}
    (ha : a ∈ sourceList d r C Y η good s i y) :
    (if keepSupport d C Y η s i a then (1 : ℝ) else 0) =
      sourceWeight d Y s (sourcePreimage C Y η s i a) := by
  have hsrc := sourcePreimage_mem d r C Y η good s i y ha
  have he := (Finset.mem_filter.mp hsrc).2
  unfold sourceWeight
  rw [he]
  simp only [keepSupport, sourcePreimage, PureLists.rawSource]
  split_ifs <;> rfl

theorem list_card_le_sources (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k C Y)) (y : ℕ) :
    ((ListFilter.list (sourceList d r C Y η good) (keepSupport d C Y η)
      s i y).card : ℝ) ≤
      ∑ dj ∈ shiftIncidences (words Y η)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val, sourceWeight d Y s dj := by
  have hh := (PureLists.weighted_injection_loss (sourceList d r C Y η good s i y)
    (shiftIncidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val)
    (sourcePreimage C Y η s i) (sourcePreimage_injOn d r C Y η good s i y)
    (fun _ ha => sourcePreimage_mem d r C Y η good s i y ha)
    (sourceWeight d Y s) (by norm_num : (0 : ℝ) < 1)
    (fun dj _ => (sourceWeight_bounds d Y s dj).1)
    (fun dj _ => (sourceWeight_bounds d Y s dj).2)).1
  have hz : ((ListFilter.list (sourceList d r C Y η good)
      (keepSupport d C Y η) s i y).card : ℝ) =
      ∑ a ∈ sourceList d r C Y η good s i y,
        sourceWeight d Y s (sourcePreimage C Y η s i a) := by
    calc
      _ = ∑ _a ∈ ListFilter.list (sourceList d r C Y η good)
          (keepSupport d C Y η) s i y, (1 : ℝ) := by simp
      _ = _ := by
        rw [ListFilter.list, Finset.sum_filter]
        exact Finset.sum_congr rfl (fun a ha => support_sourceWeight d r C Y η good s i y ha)
  rw [hz]
  linarith

def sourceWeightSum (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) : ℝ :=
  ∑ dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y), sourceWeight d Y s dj

def markedPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) (i : Fin (k C Y)) :=
  ListFilter.list (sourceList d r C Y η good) (keepSupport d C Y η) s i (ys i)

theorem path_card_le_sources (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (ys : Fin (k C Y) → ℕ) :
    (∑ i, ((markedPath d r C Y η good s ys i).card : ℝ)) ≤ sourceWeightSum d C Y η s := by
  have hsum := sum_le_sum (s := univ)
    (fun i _ => list_card_le_sources d r C Y η good s i (ys i))
  have hsource : (∑ i : Fin (k C Y), ∑ dj ∈ shiftIncidences (words Y η)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val i.val, sourceWeight d Y s dj) =
      sourceWeightSum d C Y η s := by
    apply LambertDigits.Poisson.Hits.sum_fin_source_fibers_weighted
    intro dj hdj
    obtain ⟨ha, hj⟩ := mem_product.mp hdj
    exact (source_shift_lt (dilations_pos ha) (dilations_le ha)
      (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
  exact hsum.trans_eq hsource

theorem field_b_le_sourceMean (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C Y η good K).b ≤
      (∑ s, initialWeight Y s * sourceWeightSum d C Y η s) /
        LambertDigits.Additive.Model.TameParameters.J C Y η := by
  unfold ReadField.b
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
  unfold ReadField.expectation
  rw [sum_comm]
  calc
    _ = ∑ x, (field d r C Y η good K).P s x * ∑ i, ((x i).card : ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [← mul_sum]
      congr 1
      change (∑ a, (ReadField.hits x a : ℝ)) = ∑ i, ((x i).card : ℝ)
      exact_mod_cast ReadField.sum_hits_eq_sum_card x
    _ ≤ ∑ x, (field d r C Y η good K).P s x * sourceWeightSum d C Y η s := by
      apply sum_le_sum
      intro x hx
      by_cases hp : (field d r C Y η good K).P s x = 0
      · simp only [hp, zero_mul, le_refl]
      · obtain ⟨ys, hys, _⟩ := DiscreteDistribution.image_mass_ne_zero_iff _ _ _ |>.mp hp
        apply mul_le_mul_of_nonneg_left _ ((field d r C Y η good K).P_nonneg s x)
        subst x
        exact path_card_le_sources d r C Y η good s ys
    _ = sourceWeightSum d C Y η s := by
      rw [← sum_mul, (field d r C Y η good K).P_sum, one_mul]

theorem sourceWeight_initialMean (Y : ℝ) {a : ℕ} (ha : 0 < a) (haQ : a ∣ Q Y) (j : ℕ) :
    (∑ s : Fin (Q Y), initialWeight Y s * sourceWeight d Y s (a, j)) =
      d.initialClippedSupportMean Y a j := by
  simp only [sourceWeight, PartiallyActiveClassField.smallSource_eq_gcd Y _ ha haQ j]
  rfl

theorem field_b_le_density_error (r C : ℕ) (Y η ε : ℝ)
    (haQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hmean : ∀ a ∈ words Y η, ∀ j,
      d.initialClippedSupportMean Y a j ≤ d.supportDensity + ε)
    (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), DataSourceModel.Coupling d C Y s) :
    (field d r C Y η good K).b ≤
      ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) / LambertDigits.Additive.Model.TameParameters.J C Y η) *
        (d.supportDensity + ε) := by
  apply (field_b_le_sourceMean d r C Y η good K).trans
  have hsum : (∑ s : Fin (Q Y), initialWeight Y s * sourceWeightSum d C Y η s) =
      ∑ dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y),
        d.initialClippedSupportMean Y dj.1 dj.2 := by
    simp only [sourceWeightSum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro dj hdj
    have ha := (mem_product.mp hdj).1
    exact sourceWeight_initialMean d Y (dilations_pos ha) (haQ _ ha) dj.2
  rw [hsum, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _dj ∈ incidences (words Y η) (LambertDigits.Additive.Model.TameParameters.LPrime C Y),
        (d.supportDensity + ε) := sum_le_sum (fun dj hdj => hmean _ (mem_product.mp hdj).1 _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_incidences]; rfl

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
