import LambertDigits.Additive.NonlinearFieldNormalization
import LambertDigits.Additive.NonlinearClassExceptions
import LambertDigits.Arithmetic.Model.DeletionCost

/-! # Literal nonlinear read deletions on the unchanged initial classes -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Topology Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the two
original incidence-deletion tests use their exact integer cutoffs. -/
def readFailure (Y : ℝ) (a t : ℕ) : Prop :=
  PaperArray.mStar Y < wordDivisorMultiplicity (PaperArray.fullWords Y) (a+t) ∨
    PaperArray.smallBudget Y < smallOmega (D Y) (coloredSmallPart (Q Y) a t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
per-offset incidence cost of the two original deletion tests. -/
def readDeletionCost (Y : ℝ) (ds : Finset ℕ) (L a t : ℕ) : ℝ :=
  if readFailure Y a t then ((shiftIncidences ds L a t).card : ℝ) else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
full-mask deleted incidence sum in one original class. -/
def readDiscardSum (alpha η Y : ℝ) (a : Fin (Q Y)) : ℝ :=
  ∑t∈offsets alpha Y, if readMask alpha η Y a t then (0 : ℝ)
    else (shiftIncidences (words η Y) (readLength alpha Y) a.val t).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
read loss is averaged under the unchanged original class weights. -/
def readDiscardMean (alpha η Y : ℝ) : ℝ :=
  ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*readDiscardSum alpha η Y a

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
read-loss cost is normalized by all original nonlinear target cells. -/
def readDiscardIntensity (alpha η Y : ℝ) : ℝ :=
  readDiscardMean alpha η Y/cellCount alpha η Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
integer deletion event is exactly the original real-threshold event. -/
theorem readFailureIffReal {Y : ℝ} (hm : 0 ≤ m1 Y) (a t : ℕ) :
    readFailure Y a t ↔
      m1 Y < (wordMultiplicity (PaperArray.fullWords Y) (a+t) : ℝ) ∨
      B1 Y < (OmegaIn (Set.Iic (D Y)) (Nat.gcd (Q Y) (a+t)) : ℝ) := by
  have hs (n : ℕ) : smallOmega (D Y) n=OmegaIn (Set.Iic (D Y)) n := by
    unfold smallOmega smallPrimeFactors OmegaIn
    apply sum_congr
    · ext p; simp only [mem_filter,Set.mem_Iic]
    · intro p hp; rfl
  simp only [readFailure,PaperArray.mStar,PaperArray.smallBudget,
    wordDivisorMultiplicity,wordMultiplicity,coloredSmallPart,hs,
    Nat.floor_lt hm,Nat.floor_lt (show 0 ≤ B1 Y from sq_nonneg _)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the free
original deletion moment applies to the actual nonlinear incidence lengths. -/
theorem readDeletionOffsetMeanLe {Y : ℝ} (hm : 0 < m1 Y)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d∣Q Y)
    (ds : Finset ℕ) (hds : ds ⊆ PaperArray.fullWords Y) (L t : ℕ) :
    (∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*readDeletionCost Y ds L a.val t) ≤
      PaperArray.deletionRate Y := by
  let f : ℕ → ℝ := fun a =>
    if m1 Y < (wordMultiplicity (PaperArray.fullWords Y) (a+t) : ℝ) ∨
      B1 Y < (OmegaIn (Set.Iic (D Y)) (Nat.gcd (Q Y) (a+t)) : ℝ)
    then (wordMultiplicity (PaperArray.fullWords Y) (a+t) : ℝ) else 0
  have hpos : ∀ d∈ds, 0 < d := fun d hd => by
    have := (mem_Ioc.mp (hds hd)).1
    omega
  have hpoint (a : ℕ) : readDeletionCost Y ds L a t ≤ f a := by
    have hc := card_shift_incidences_le_word_multiplicity hpos hds L a t
    unfold readDeletionCost
    rw [propext (readFailureIffReal hm.le a t)]
    dsimp only [f]
    split_ifs
    · exact_mod_cast hc
    · exact le_rfl
  have hfin := residueAverage_deletion_cost_le (Set.Iic (D Y)) (Q_pos Y) (D_pos Y)
    (PaperArray.fullWords Y) (fun _ h => h)
    (fun d hd => hdQ d (by have := (mem_Ioc.mp hd).1; omega) (mem_Ioc.mp hd).2)
    (z := (3/2 : ℝ)) (m := m1 Y) (B := B1 Y)
    (by norm_num) (by norm_num) hm (fun _ _ h => h) t
  have hexp : 2*(((3/2 : ℝ)-1)*(∑p∈(D Y).primesLE,(p : ℝ)⁻¹)+momentError (3/2))=
      (∑p∈(D Y).primesLE,(p : ℝ)⁻¹)+6 := by norm_num [momentError]; ring
  rw [hexp] at hfin
  calc
    _ ≤ ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*f a.val :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpoint a.val) (by positivity)
    _ = residueAverage (Q Y) f := by
      simpa only [initialWeight,one_div] using PaperArray.initial_weight_residue_average Y f
    _ ≤ PaperArray.deletionRate Y := hfin

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), a discarded
read is charged either to its genuine bad class or its actual deletion test. -/
theorem readDiscardSumLe (alpha η Y : ℝ) (a : Fin (Q Y)) :
    readDiscardSum alpha η Y a ≤
      (if ¬initialGood alpha Y a then (incidenceCount alpha η Y : ℝ) else 0)+
      ∑t∈offsets alpha Y,readDeletionCost Y (words η Y) (readLength alpha Y) a.val t := by
  have hpoint (t : ℕ) :
      (if readMask alpha η Y a t then (0 : ℝ)
        else (shiftIncidences (words η Y) (readLength alpha Y) a.val t).card) ≤
      (if ¬initialGood alpha Y a then
        ((shiftIncidences (words η Y) (readLength alpha Y) a.val t).card : ℝ) else 0)+
      readDeletionCost Y (words η Y) (readLength alpha Y) a.val t := by
    by_cases hg : initialGood alpha Y a
    · by_cases hd : readFailure Y a.val t
      · have hnot : ¬readMask alpha η Y a t := by
          intro hr
          rcases hd with hm | hB
          · exact (not_lt_of_ge hr.1.2.1) hm
          · exact (not_lt_of_ge hr.1.2.2) hB
        simp only [hnot,ite_false,hg,not_true_eq_false,readDeletionCost,hd,ite_true,zero_add,le_refl]
      · have hc : wordDivisorMultiplicity (PaperArray.fullWords Y) (a.val+t) ≤ PaperArray.mStar Y ∧
            smallOmega (D Y) (coloredSmallPart (Q Y) a.val t) ≤ PaperArray.smallBudget Y :=
          ⟨le_of_not_gt (fun h => hd (Or.inl h)),le_of_not_gt (fun h => hd (Or.inr h))⟩
        by_cases hf : (shiftIncidences (words η Y) (readLength alpha Y) a.val t).Nonempty
        · have hr : readMask alpha η Y a t := ⟨⟨hg,hc.1,hc.2⟩,hf⟩
          simp only [hr,ite_true,hg,not_true_eq_false,ite_false,readDeletionCost,hd,add_zero,le_refl]
        · have he := not_nonempty_iff_eq_empty.mp hf
          simp only [he,card_empty,Nat.cast_zero,ite_self,hg,not_true_eq_false,ite_false,
            readDeletionCost,hd,add_zero,le_refl]
    · have hnot : ¬readMask alpha η Y a t := fun hr => hg hr.1.1
      have hn : 0 ≤ readDeletionCost Y (words η Y) (readLength alpha Y) a.val t := by
        unfold readDeletionCost
        split_ifs <;> positivity
      simp only [hnot,ite_false,hg,not_false_eq_true,ite_true]
      linarith
  calc
    _ ≤ ∑t∈offsets alpha Y,
        ((if ¬initialGood alpha Y a then
          ((shiftIncidences (words η Y) (readLength alpha Y) a.val t).card : ℝ) else 0)+
          readDeletionCost Y (words η Y) (readLength alpha Y) a.val t) :=
      sum_le_sum (fun t _ => hpoint t)
    _ = _+_ := sum_add_distrib
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      by_cases hg : initialGood alpha Y a
      · simp only [hg,not_true_eq_false,ite_false,sum_const_zero,le_refl]
      · simp only [hg,not_false_eq_true,ite_true]
        exact_mod_cast sum_shift_incidences_le (words η Y) (offsets alpha Y) (readLength alpha Y) a.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
original read-loss mean is bounded by its class and incidence deletion costs. -/
theorem readDiscardMeanLe {alpha η Y : ℝ} (hη : η ≤ 1/2) (hm : 0 < m1 Y)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d∣Q Y) :
    readDiscardMean alpha η Y ≤ (incidenceCount alpha η Y : ℝ)*classFailureMass alpha Y+
      ((offsets alpha Y).card : ℝ)*PaperArray.deletionRate Y := by
  calc
    _ ≤ ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*
        ((if ¬initialGood alpha Y a then (incidenceCount alpha η Y : ℝ) else 0)+
          ∑t∈offsets alpha Y,readDeletionCost Y (words η Y) (readLength alpha Y) a.val t) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (readDiscardSumLe alpha η Y a) (by positivity))
    _ = (incidenceCount alpha η Y : ℝ)*classFailureMass alpha Y+
        ∑t∈offsets alpha Y,∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*
          readDeletionCost Y (words η Y) (readLength alpha Y) a.val t := by
      simp only [mul_add,sum_add_distrib,mul_sum]
      rw [sum_comm]
      congr 1
      unfold classFailureMass
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      split_ifs <;> ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∑_t∈offsets alpha Y,PaperArray.deletionRate Y := sum_le_sum (fun t ht =>
          readDeletionOffsetMeanLe hm hdQ (words η Y) (dilations_subset_half _ hη)
            (readLength alpha Y) t)
        _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
original incidence read-loss mean is always nonnegative. -/
theorem readDiscardMeanNonneg (alpha η Y : ℝ) : 0 ≤ readDiscardMean alpha η Y := by
  unfold readDiscardMean readDiscardSum
  exact sum_nonneg fun a _ => mul_nonneg (by positivity)
    (sum_nonneg fun t _ => by split_ifs <;> positivity)

end LambertDigits.Additive.Nonlinear
