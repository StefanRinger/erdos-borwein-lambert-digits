import LambertDigits.Additive.ColoredPhaseRestorationMean
import LambertDigits.Additive.PhaseOutputPositions
import LambertDigits.Additive.Model.TameRecovery
import LambertDigits.Additive.Model.TameOutsideSources

/-! # Exact comparison of inner phase voids with genuine nonvalues

Only the free geometric outside-source lemma is used from the tame
argument; no prime-value-one assumption enters any statement here.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The source-list inner void is literally the established arithmetic inner void. -/
theorem arithmeticInnerVoidIff (w : ℕ → ℕ) (m L x : ℕ) :
    arithmeticInnerVoid w m L x ↔ LambertDigits.Additive.Model.TameModel.innerEmpty w m L x := by
  unfold arithmeticInnerVoid LambertDigits.Additive.Model.TameModel.innerEmpty
  constructor
  · intro h j hj hland
    apply h j hj
    unfold shift at hland
    omega
  · intro h j hj hland
    apply h j hj
    unfold shift
    omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
An actual inner empty cell is a true arithmetic nonvalue or has a genuine
outside source; no independence or probabilistic replacement is involved. -/
theorem arithmeticInnerVoidIndicatorLe (w : ℕ → ℕ) (m L x : ℕ) :
    (if arithmeticInnerVoid w m L x then (1 : ℝ) else 0) ≤
      LambertDigits.Additive.Model.TameModel.emptyIndicator w (m+x) +
        if LambertDigits.Additive.Model.TameModel.outsideHits w m L x then 1 else 0 := by
  rw [propext (arithmeticInnerVoidIff w m L x)]
  exact LambertDigits.Additive.Model.TameModel.inner_empty_indicator_le w m L x

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual phase exterior loss is bounded by g times the original full-word
exterior cell test, using exactly the unchanged phase normalization. -/
theorem phaseExteriorCellMeanLe (w : ℕ → ℕ) (ds : Finset ℕ)
    (hds : ds.Nonempty) (x₀ ell L n : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ < ell) (hphase : g ∣ ell-x₀) (b : Fin g) :
    ((∑ dx ∈ phaseCells ds x₀ ell n g b,
      if LambertDigits.Additive.Model.TameModel.outsideHits w (coverIndex dx.1 n) L dx.2 then (1 : ℝ) else 0) /
      (phaseCellCount ds x₀ ell g : ℝ)) ≤
      (g : ℝ) * ((∑ d ∈ ds, LambertDigits.Additive.Model.TameModel.outsideCellTest w (coverIndex d n) L x₀ ell) /
        (ds.card : ℝ)) := by
  have hdsR : (0 : ℝ) < ds.card := by exact_mod_cast card_pos.mpr hds
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hlen : (0 : ℝ) < ((ell-x₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hx
  calc
    _ ≤ (∑ dx ∈ cells ds x₀ ell,
        if LambertDigits.Additive.Model.TameModel.outsideHits w (coverIndex dx.1 n) L dx.2 then (1 : ℝ) else 0) /
        (phaseCellCount ds x₀ ell g : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro dx hdx hnot
      split_ifs <;> norm_num
    _ = _ := by
      unfold cells phaseCellCount LambertDigits.Additive.Model.TameModel.outsideCellTest
      simp only [sum_product,Nat.cast_mul]
      rw [Nat.cast_div hphase hgR.ne']
      simp_rw [← sum_div]
      field_simp
      <;> ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true inner phase void is bounded by the actual nonvalue phase test and
the established full-word exterior-source cost, with only the exact factor g. -/
theorem arithmeticPhaseInnerMeanLeOutputExterior (w : ℕ → ℕ) (ds : Finset ℕ)
    (hds : ds.Nonempty) (x₀ ell L n : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ < ell) (hphase : g ∣ ell-x₀) (b : Fin g) :
    arithmeticPhaseInnerMean w ds x₀ ell L n n g b ≤
      phaseOutputCellMean (LambertDigits.Additive.Model.TameModel.emptyIndicator w) ds x₀ ell n g b +
        (g : ℝ) * ((∑ d ∈ ds, LambertDigits.Additive.Model.TameModel.outsideCellTest w (coverIndex d n) L x₀ ell) /
          (ds.card : ℝ)) := by
  have hsum := sum_le_sum (s := phaseCells ds x₀ ell n g b)
    (fun dx _ => arithmeticInnerVoidIndicatorLe w (coverIndex dx.1 n) L dx.2)
  have hnorm := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (phaseCellCount ds x₀ ell g))
  rw [sum_add_distrib,add_div] at hnorm
  exact hnorm.trans (add_le_add le_rfl (phaseExteriorCellMeanLe w ds hds x₀ ell L n hg hx hphase b))

end LambertDigits.Additive
