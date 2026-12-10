import LambertDigits.Additive.SingleCellRestoration
import LambertDigits.Additive.PhaseOutputPositions

/-! # Exact complementary count tests and the literal height-phase mass -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The test one has total mass one under the original field, on all J cells. -/
theorem singleCellTestMeanOne {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (hJ : 0 < J) : singleCellTestMean F (fun _ => 1)=1 := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hpath (x : Fin k → Finset (Fin J)) : singleCellPathMean x (fun _ => 1)=1 := by
    simp [singleCellPathMean,hJ0]
  rw [singleCellTestMeanExpectation]
  simp only [hpath,ReadField.expectation,mul_one,F.P_sum]
  exact F.π_sum

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Complementary bounded count tests sum to one under the unchanged field law. -/
theorem singleCellTestMeanComplement {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (hJ : 0 < J) (φ : ℕ → ℝ) :
    singleCellTestMean F (fun n => 1-φ n)=1-singleCellTestMean F φ := by
  have he : singleCellTestMean F (fun n => 1-φ n)=
      singleCellTestMean F (fun _ => 1)-singleCellTestMean F φ := by
    unfold singleCellTestMean ReadField.expectation
    simp only [mul_sub,sum_sub_distrib,sub_div]
  rw [he,singleCellTestMeanOne F hJ]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Complementary true output tests sum to the actual height-phase count. -/
theorem phaseDyadicTestComplement (a : ℕ → ℝ) (g : ℕ) (b : Fin g) (Y : ℝ) :
    dyadicMean (phaseOutputTest (fun n => 1-a n) g b) Y =
      dyadicMean (phaseOutputTest (fun _ => 1) g b) Y-
        dyadicMean (phaseOutputTest a g b) Y := by
  have he : phaseOutputTest (fun n => 1-a n) g b =
      (fun n => phaseOutputTest (fun _ => 1) g b n-phaseOutputTest a g b n) := by
    funext n
    unfold phaseOutputTest
    split_ifs <;> simp
  rw [he]
  simp only [dyadicMean,intervalSum,sum_sub_distrib,sub_div]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true height phase has its literal cardinal count in every dyadic interval. -/
theorem phaseDyadicOneEqClass (g : ℕ) (b : Fin g) (Y : ℝ) :
    (g : ℝ)*dyadicMean (phaseOutputTest (fun _ => 1) g b) Y =
      ((g : ℝ)*(initialClass Y g b.val).card)/Y := by
  unfold dyadicMean intervalSum phaseOutputTest initialClass sample
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Nat.ModEq,Nat.mod_eq_of_lt b.isLt]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The c/Y normalization of every true height phase tends to one through
all real cutoffs, with no restriction to a selected scale set. -/
theorem phaseDyadicOneTendsto {g : ℕ} (hg : 0 < g) (b : Fin g) :
    Tendsto (fun Y : ℝ => (g : ℝ)*dyadicMean (phaseOutputTest (fun _ => 1) g b) Y)
      atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr := tendsto_id.const_div_atTop ((g : ℝ)+1)
  filter_upwards [eventually_gt_atTop (0 : ℝ),hr.eventually (gt_mem_nhds hε)] with Y hY herr
  rw [phaseDyadicOneEqClass,Real.dist_eq]
  have he : ((g : ℝ)*(initialClass Y g b.val).card)/Y-1 =
      ((g : ℝ)*(initialClass Y g b.val).card-Y)/Y := by field_simp
  rw [he,abs_div,abs_of_pos hY]
  exact (div_le_div_of_nonneg_right (initial_class_card_error hY.le hg).le hY.le).trans_lt herr

end LambertDigits.Additive
