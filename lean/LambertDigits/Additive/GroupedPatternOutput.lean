import LambertDigits.Additive.GroupedPatternPositions
import LambertDigits.Additive.GroupedPatternRates
import LambertDigits.Additive.NonlinearOutputSources

/-! # Genuine grouped inner sources and the unchanged exterior AP cost -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal inner-group void statistic is nonnegative. -/
theorem groupedInnerVoidMeanNonneg (w : ℕ → ℕ) (F ds : Finset ℕ) (x₀ ell L : ℕ)
    (r : Fin (patternSpan F)) (n : ℕ) : 0 ≤ groupedInnerVoidMean w F ds x₀ ell L r n := by
  unfold groupedInnerVoidMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal inner-group void statistic is a bounded test before every source average. -/
theorem groupedInnerVoidMeanLeOne (w : ℕ → ℕ) (F ds : Finset ℕ) (x₀ ell L : ℕ)
    (r : Fin (patternSpan F)) (n : ℕ) : groupedInnerVoidMean w F ds x₀ ell L r n ≤ 1 := by
  unfold groupedInnerVoidMean
  by_cases hz : ds.card*patternBlocks F x₀ ell=0
  · simp only [hz,Nat.cast_zero,div_zero,zero_le_one]
  · have hJ : (0 : ℝ)<(ds.card*patternBlocks F x₀ ell : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    apply (div_le_one hJ).mpr
    calc
      _ ≤ ∑ _du∈groupedCells F ds x₀ ell,(1 : ℝ) :=
        sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp [groupedCellsCard]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
exact group normalization turns original exterior cells into the original exterior word test. -/
theorem groupedExteriorNormalization (w : ℕ → ℕ) (F ds : Finset ℕ)
    (x₀ ell L n : ℕ) (hds : ds.Nonempty) (hx : x₀ < ell)
    (hb : 0 < patternBlocks F x₀ ell) :
    (((cells ds x₀ ell).filter (fun dx =>
      TameModel.outsideHits w (coverIndex dx.1 n) L dx.2)).card : ℝ)/
        (ds.card*patternBlocks F x₀ ell : ℕ) =
      (((ell-x₀ : ℕ) : ℝ)/patternBlocks F x₀ ell)*
        ((∑d∈ds,TameModel.outsideCellTest w (coverIndex d n) L x₀ ell)/(ds.card : ℝ)) := by
  have hd : (ds.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hds).ne'
  have hbR : (patternBlocks F x₀ ell : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hl : ((ell-x₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hx).ne'
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    cells,sum_product,TameModel.outsideCellTest,←sum_div,Nat.cast_mul]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
uniform residue average preserves the exact exterior normalization. -/
theorem groupedInnerAverageLe (w : ℕ → ℕ) (F ds : Finset ℕ)
    (x₀ ell L n : ℕ) (hds : ds.Nonempty) (hx : x₀ < ell)
    (hb : 0 < patternBlocks F x₀ ell) :
    (∑r : Fin (patternSpan F),groupedInnerVoidMean w F ds x₀ ell L r n)/(patternSpan F : ℝ) ≤
      (∑r : Fin (patternSpan F),groupedOutputMean (patternVoidIndicator w F) F ds x₀ ell r n)/
        (patternSpan F : ℝ)+
      (((ell-x₀ : ℕ) : ℝ)/patternBlocks F x₀ ell)*
        ((∑d∈ds,TameModel.outsideCellTest w (coverIndex d n) L x₀ ell)/(ds.card : ℝ)) := by
  have hM : (patternSpan F : ℝ) ≠ 0 := by exact_mod_cast (patternSpanPositive F).ne'
  have h := sum_le_sum (s := (univ : Finset (Fin (patternSpan F))))
    (fun r _ => groupedInnerVoidMeanLe w F ds x₀ ell L r n)
  simp_rw [groupedExteriorNormalization w F ds x₀ ell L n hds hx hb] at h
  have hn := div_le_div_of_nonneg_right h (Nat.cast_nonneg (patternSpan F) (α := ℝ))
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    add_div,mul_div_cancel_left₀ _ hM] using hn

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original group void uses the full AP law and one independent uniform grouping residue. -/
def groupedSampleInnerVoidMean (w : ℕ → ℕ) (F ds : Finset ℕ) (x₀ ell L : ℕ)
    (N : ℝ) (Q : ℕ) : ℝ :=
  samplesMean N Q (fun n =>
    (∑r : Fin (patternSpan F),groupedInnerVoidMean w F ds x₀ ell L r n)/(patternSpan F : ℝ))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
true grouped AP recovery has only the original exterior mean times the proved finite normalization. -/
theorem groupedSampleInnerLeOutput (w : ℕ → ℕ) (F ds : Finset ℕ)
    (x₀ ell L : ℕ) (N : ℝ) {Q : ℕ} (hQ : 0 < Q)
    (hds : ds.Nonempty) (hx : x₀ < ell) (hb : 0 < patternBlocks F x₀ ell) :
    groupedSampleInnerVoidMean w F ds x₀ ell L N Q ≤
      groupedSampleOutputMean (patternVoidIndicator w F) F ds x₀ ell N Q+
      (((ell-x₀ : ℕ) : ℝ)/patternBlocks F x₀ ell)*
        ((∑d∈ds,samplesMean N Q (fun n =>
          TameModel.outsideCellTest w (coverIndex d n) L x₀ ell))/(ds.card : ℝ)) := by
  rw [←nonlinearSampleWordAverage ds N hQ]
  unfold groupedSampleInnerVoidMean groupedSampleOutputMean
  simp_rw [←sum_point_mass_mul hQ]
  have hs := sum_le_sum (s := sample N) (fun n _ =>
    mul_le_mul_of_nonneg_left (groupedInnerAverageLe w F ds x₀ ell L n hds hx hb)
      (point_mass_nonneg N Q n))
  apply hs.trans_eq
  simp only [mul_add,sum_add_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  ring

namespace GroupedTame
open PaperParameter PaperArray

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual tame inner pattern mean on the original full AP law. -/
def innerVoidSampleMean (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) : ℝ :=
  groupedSampleInnerVoidMean f F (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) (N Y) (Q Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual tame pattern output mean on the unchanged source sample. -/
def outputSampleMean (F : Finset ℕ) (C : ℕ) (Y η : ℝ) (test : ℕ → ℝ) : ℝ :=
  groupedSampleOutputMean test F (words Y η) (TameParameters.x0 C Y) (ell Y) (N Y) (Q Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), finite
tame recovery preserves the original exterior AP term exactly. -/
theorem innerVoidSampleLeOutput (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) {Y η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hx : TameParameters.x0 C Y < ell Y)
    (hb : 0 < patternBlocks F (TameParameters.x0 C Y) (ell Y)) :
    innerVoidSampleMean F f C Y η ≤ outputSampleMean F C Y η (patternVoidIndicator f F)+
      (((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
        patternBlocks F (TameParameters.x0 C Y) (ell Y))*TameModel.outsideMean f C Y η := by
  have h := groupedSampleInnerLeOutput f F (words Y η) (TameParameters.x0 C Y)
    (ell Y) (TameParameters.LPrime C Y) (N Y) (Q_pos Y)
    (dilations_nonempty (D_pos Y) hη hη1) hx hb
  simpa only [innerVoidSampleMean,outputSampleMean,TameModel.outsideMean,M,
    sample_eq_sample,total_weight_eq_point_mass,←sum_point_mass_mul (Q_pos Y)] using h

end GroupedTame
end LambertDigits.Additive
