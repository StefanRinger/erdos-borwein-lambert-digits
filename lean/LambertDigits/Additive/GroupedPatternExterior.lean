import LambertDigits.Additive.GroupedCells
import LambertDigits.Additive.WordPositions
import LambertDigits.Additive.Model.TameOutsideSources
import LambertDigits.Additive.Model.TameRecovery

/-! # Literal nonvalue patterns and exterior recovery on disjoint groups -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original full nonvalue pattern, including a possible zero offset. -/
def patternVoidIndicator (w : ℕ → ℕ) (F : Finset ℕ) (m : ℕ) : ℝ :=
  if ∀f∈F,H w (m+f)=0 then 1 else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual nonvalue-pattern indicator is nonnegative. -/
theorem patternVoidIndicatorNonneg (w : ℕ → ℕ) (F : Finset ℕ) (m : ℕ) :
    0 ≤ patternVoidIndicator w F m := by unfold patternVoidIndicator; split_ifs <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual nonvalue-pattern indicator is bounded by one. -/
theorem patternVoidIndicatorLeOne (w : ℕ → ℕ) (F : Finset ℕ) (m : ℕ) :
    patternVoidIndicator w F m ≤ 1 := by unfold patternVoidIndicator; split_ifs <;> norm_num

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal output test at every starting position of one retained group residue. -/
def groupedWordTest (a : ℕ → ℝ) (F : Finset ℕ) (x₀ ell : ℕ)
    (r : Fin (patternSpan F)) (m : ℕ) : ℝ :=
  (∑u∈range (patternBlocks F x₀ ell),a (m+groupedStart F x₀ r u))/patternBlocks F x₀ ell

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original output-group mean retains every actual dilation. -/
def groupedOutputMean (a : ℕ → ℝ) (F ds : Finset ℕ) (x₀ ell : ℕ)
    (r : Fin (patternSpan F)) (n : ℕ) : ℝ :=
  (∑d∈ds,groupedWordTest a F x₀ ell r (coverIndex d n))/(ds.card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original inner-source group is empty exactly when each of its pattern cells is empty. -/
def groupedInnerVoidMean (w : ℕ → ℕ) (F ds : Finset ℕ) (x₀ ell L : ℕ)
    (r : Fin (patternSpan F)) (n : ℕ) : ℝ :=
  (∑du∈groupedCells F ds x₀ ell,
    if ∀f∈F,TameModel.innerEmpty w (coverIndex du.1 n) L (groupedStart F x₀ r du.2+f)
    then (1 : ℝ) else 0)/(ds.card*patternBlocks F x₀ ell : ℕ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), a
literal empty inner pattern is an original empty pattern or contains a genuine exterior source. -/
theorem groupedInnerVoidIndicatorLe (w : ℕ → ℕ) (F : Finset ℕ) (m L x : ℕ) :
    (if ∀f∈F,TameModel.innerEmpty w m L (x+f) then (1 : ℝ) else 0) ≤
      patternVoidIndicator w F (m+x)+
        if ∃f∈F,TameModel.outsideHits w m L (x+f) then 1 else 0 := by
  by_cases hi : ∀f∈F,TameModel.innerEmpty w m L (x+f)
  · rw [if_pos hi]
    by_cases hv : ∀f∈F,H w (m+x+f)=0
    · simp only [patternVoidIndicator,hv,ite_true]
      split_ifs <;> norm_num
    · have hout : ∃f∈F,TameModel.outsideHits w m L (x+f) := by
        push_neg at hv
        obtain ⟨f,hf,hneq⟩ := hv
        rcases TameModel.inner_empty_or_outside w m L (x+f) (hi f hf) with hzero | hex
        · exact False.elim (hneq (by simpa only [Nat.add_assoc] using hzero))
        · exact ⟨f,hf,hex⟩
      rw [if_pos hout]
      linarith [patternVoidIndicatorNonneg w F (m+x)]
  · rw [if_neg hi]
    split_ifs <;> linarith [patternVoidIndicatorNonneg w F (m+x)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), for a
fixed grouping residue every original exterior target cell is charged at most once. -/
theorem groupedExteriorCountLe (w : ℕ → ℕ) (F ds : Finset ℕ) (x₀ ell L : ℕ)
    (r : Fin (patternSpan F)) (n : ℕ) :
    ((groupedCells F ds x₀ ell).filter (fun du =>
      ∃f∈F,TameModel.outsideHits w (coverIndex du.1 n) L
        (groupedStart F x₀ r du.2+f))).card ≤
      ((cells ds x₀ ell).filter (fun dx =>
        TameModel.outsideHits w (coverIndex dx.1 n) L dx.2)).card := by
  let E := (cells ds x₀ ell).filter (fun dx =>
    TameModel.outsideHits w (coverIndex dx.1 n) L dx.2)
  apply (card_le_card (show (groupedCells F ds x₀ ell).filter (fun du =>
      ∃f∈F,TameModel.outsideHits w (coverIndex du.1 n) L
        (groupedStart F x₀ r du.2+f)) ⊆ groupedTargets F ds x₀ ell r E from ?_)).trans
    (groupedTargetsCardLe F ds x₀ ell r E)
  intro du hdu
  obtain ⟨hdu,f,hf,hext⟩ := mem_filter.mp hdu
  exact mem_filter.mpr ⟨hdu,f,hf,mem_filter.mpr ⟨groupedMemberInside r hdu hf,hext⟩⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
full finite grouped-source recovery uses the original output test and the unchanged exterior cells. -/
theorem groupedInnerVoidMeanLe (w : ℕ → ℕ) (F ds : Finset ℕ) (x₀ ell L : ℕ)
    (r : Fin (patternSpan F)) (n : ℕ) :
    groupedInnerVoidMean w F ds x₀ ell L r n ≤
      groupedOutputMean (patternVoidIndicator w F) F ds x₀ ell r n+
      (((cells ds x₀ ell).filter (fun dx =>
        TameModel.outsideHits w (coverIndex dx.1 n) L dx.2)).card : ℝ)/
        (ds.card*patternBlocks F x₀ ell : ℕ) := by
  have hs := sum_le_sum (s := groupedCells F ds x₀ ell)
    (fun du _ => groupedInnerVoidIndicatorLe w F (coverIndex du.1 n) L (groupedStart F x₀ r du.2))
  have hdiv := div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (ds.card*patternBlocks F x₀ ell) (α := ℝ))
  rw [sum_add_distrib,add_div] at hdiv
  have hc : (∑du∈groupedCells F ds x₀ ell,
      if ∃f∈F,TameModel.outsideHits w (coverIndex du.1 n) L
        (groupedStart F x₀ r du.2+f) then (1 : ℝ) else 0) ≤
      (((cells ds x₀ ell).filter (fun dx =>
        TameModel.outsideHits w (coverIndex dx.1 n) L dx.2)).card : ℝ) := by
    simpa only [sum_boole] using Nat.cast_le.mpr (groupedExteriorCountLe w F ds x₀ ell L r n)
  apply hdiv.trans
  have heq : (∑du∈groupedCells F ds x₀ ell,
      patternVoidIndicator w F (coverIndex du.1 n+groupedStart F x₀ r du.2))/
        (ds.card*patternBlocks F x₀ ell : ℕ) =
      groupedOutputMean (patternVoidIndicator w F) F ds x₀ ell r n := by
    simp only [groupedCells,sum_product,groupedOutputMean,groupedWordTest,
      ←sum_div,div_div,Nat.cast_mul,mul_comm]
  rw [heq]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))

end LambertDigits.Additive
