import LambertDigits.Additive.ActiveReadDeletion

/-! # Exact incidence loss of the genuine coloured read mask -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual fiber discarded by the full coloured read mask, including its nonempty-read test. -/
def readMaskDiscardCost (w : ℕ → ℕ) (Y : ℝ) (good : Prop)
    (ds : Finset ℕ) (L a t : ℕ) : ℝ :=
  if coloredPhaseRead good ds (fullReadDilations w Y) (dilation w Y) L a
      (readMultiplicityCap w Y) (readSmallFactorCap w Y) (modulus w Y) t
    then 0 else ((shiftIncidences ds L a t).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal original class mass of a supplied actual good-class predicate. -/
def readBadClassMass (w : ℕ → ℕ) (Y : ℝ) (good : ℕ → Prop) : ℝ :=
  residueAverage (modulus w Y) (fun a => if ¬good a then (1 : ℝ) else 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the original class mean of the actual full read-mask discarded incidence sum. -/
def readMaskDiscardMean (w : ℕ → ℕ) (Y : ℝ) (good : ℕ → Prop)
    (ds T : Finset ℕ) (L : ℕ) : ℝ :=
  residueAverage (modulus w Y) (fun a => ∑ t ∈ T, readMaskDiscardCost w Y (good a) ds L a t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a read-mask failure costs either its genuine bad class or one of the two literal deletion tests; an empty fiber costs zero. -/
theorem readMaskDiscardCostLe (w : ℕ → ℕ) (Y : ℝ) (good : Prop)
    (ds : Finset ℕ) (L a t : ℕ) :
    readMaskDiscardCost w Y good ds L a t ≤
      (if ¬good then ((shiftIncidences ds L a t).card : ℝ) else 0) + readDeletionCost w Y ds L a t := by
  by_cases hg : good
  · by_cases hd : readDeletionFailure w Y a t
    · have hnot : ¬coloredPhaseRead good ds (fullReadDilations w Y) (dilation w Y) L a
          (readMultiplicityCap w Y) (readSmallFactorCap w Y) (modulus w Y) t := by
        intro hr
        rcases hd with hm | hB
        · exact (not_lt_of_ge hr.1.2.1) hm
        · exact (not_lt_of_ge hr.1.2.2) hB
      rw [readMaskDiscardCost,if_neg hnot]
      simp only [hg,not_true_eq_false,ite_false,readDeletionCost,hd,ite_true,zero_add,le_refl]
    · have hcaps : wordDivisorMultiplicity (fullReadDilations w Y) (a+t) ≤ readMultiplicityCap w Y ∧
          smallOmega (dilation w Y) (Nat.gcd (modulus w Y) (a+t)) ≤ readSmallFactorCap w Y := by
        exact ⟨le_of_not_gt (fun hm => hd (Or.inl hm)),le_of_not_gt (fun hB => hd (Or.inr hB))⟩
      by_cases hf : (shiftIncidences ds L a t).Nonempty
      · have hr : coloredPhaseRead good ds (fullReadDilations w Y) (dilation w Y) L a
            (readMultiplicityCap w Y) (readSmallFactorCap w Y) (modulus w Y) t :=
          ⟨⟨hg,hcaps.1,hcaps.2⟩,hf⟩
        rw [readMaskDiscardCost,if_pos hr]
        simp only [hg,not_true_eq_false,ite_false,readDeletionCost,hd,add_zero,le_refl]
      · have he : shiftIncidences ds L a t = ∅ := not_nonempty_iff_eq_empty.mp hf
        simp only [readMaskDiscardCost,he,card_empty,Nat.cast_zero,ite_self,hg,
          not_true_eq_false,ite_false,readDeletionCost,hd,add_zero,le_refl]
  · have hnot : ¬coloredPhaseRead good ds (fullReadDilations w Y) (dilation w Y) L a
        (readMultiplicityCap w Y) (readSmallFactorCap w Y) (modulus w Y) t := fun hr => hg hr.1.1
    have hnonneg : 0 ≤ readDeletionCost w Y ds L a t := by unfold readDeletionCost; split_ifs <;> positivity
    rw [readMaskDiscardCost,if_neg hnot]
    simp only [hg,not_false_eq_true,ite_true]
    linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), summing actual read-mask failures charges a bad class only once against its entire incidence family. -/
theorem readMaskDiscardSumLe (w : ℕ → ℕ) (Y : ℝ) (good : Prop)
    (ds T : Finset ℕ) (L a : ℕ) :
    (∑ t ∈ T, readMaskDiscardCost w Y good ds L a t) ≤
      (if ¬good then (ds.card : ℝ)*L else 0) + ∑ t ∈ T, readDeletionCost w Y ds L a t := by
  calc
    _ ≤ ∑ t ∈ T, ((if ¬good then ((shiftIncidences ds L a t).card : ℝ) else 0) +
        readDeletionCost w Y ds L a t) := sum_le_sum (fun t _ => readMaskDiscardCostLe w Y good ds L a t)
    _ = (∑ t ∈ T, if ¬good then ((shiftIncidences ds L a t).card : ℝ) else 0) +
        ∑ t ∈ T, readDeletionCost w Y ds L a t := sum_add_distrib
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      by_cases hg : good
      · simp only [hg,not_true_eq_false,ite_false,sum_const_zero,le_refl]
      · simp only [hg,not_false_eq_true,ite_true]
        exact_mod_cast sum_shift_incidences_le ds T L a

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual class-averaged read-mask loss is bounded by the genuine bad-class mass and the already proved deletion budget. -/
theorem readMaskDiscardMeanLe (w : ℕ → ℕ) (Y : ℝ) (good : ℕ → Prop)
    (hm : 0 < LambertDigits.Arithmetic.Model.PaperParameter.m1 (parameterIndex w Y))
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ dilation w Y → d ∣ modulus w Y)
    (ds T : Finset ℕ) (hds : ds ⊆ fullReadDilations w Y) (L : ℕ) :
    readMaskDiscardMean w Y good ds T L ≤
      ((ds.card : ℝ)*L)*readBadClassMass w Y good + (T.card : ℝ)*readDeletionRate w Y := by
  have hpoint : readMaskDiscardMean w Y good ds T L ≤
      ((ds.card : ℝ)*L)*readBadClassMass w Y good + readDeletionMean w Y ds T L := by
    unfold readMaskDiscardMean readBadClassMass readDeletionMean residueAverage
    calc
      _ ≤ (∑ a ∈ range (modulus w Y),
          ((if ¬good a then (ds.card : ℝ)*L else 0) + (∑ t ∈ T, readDeletionCost w Y ds L a t))) / modulus w Y :=
        div_le_div_of_nonneg_right (sum_le_sum (fun a _ => readMaskDiscardSumLe w Y (good a) ds T L a))
          (Nat.cast_nonneg _)
      _ = _ := by
        rw [sum_add_distrib,add_div]
        congr 1
        rw [← mul_div_assoc,mul_sum]
        congr 1
        apply sum_congr rfl
        intro a ha
        split_ifs <;> ring
  exact hpoint.trans (add_le_add le_rfl (readDeletionMeanLe w Y hm hdQ ds T hds L))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the full read-mask loss remains nonnegative under the original class weights. -/
theorem readMaskDiscardMeanNonneg (w : ℕ → ℕ) (Y : ℝ) (good : ℕ → Prop)
    (ds T : Finset ℕ) (L : ℕ) :
    0 ≤ readMaskDiscardMean w Y good ds T L := by
  unfold readMaskDiscardMean residueAverage
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun a _ => sum_nonneg fun t _ => by unfold readMaskDiscardCost; split_ifs <;> positivity

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.readMaskDiscardMeanLe
