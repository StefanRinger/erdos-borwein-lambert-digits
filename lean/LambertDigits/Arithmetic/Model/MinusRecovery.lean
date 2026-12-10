import LambertDigits.Arithmetic.Model.MinusRecoveryPoint
import LambertDigits.Arithmetic.Model.MinusOutsideSources
import LambertDigits.Arithmetic.Model.RecoveryFinite
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-!
# The complete weighted restoration route for n−ω(n)

The actual minus lists are first compared with the arithmetic lists
on the common raw law. Every initial class retains its weight.
Model error, remainder truncation and local deletions use the same
established costs as for the plus sign; only the right exterior has
its own majorant, also established. No new assumption is introduced.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model.MinusArray
open PaperParameter PaperArray

set_option backward.isDefEq.respectTransparency false

/-- Model error and remainder truncation are the only costs of this comparison.
No independence of the remainder field is assumed. -/
theorem model_coupling_empty_comparison (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    K.law.mean (fun nz => emptyProportion (modelListsPath Y η gut s nz)) ≤
      (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (arithList Y η gut s n)) +
      4 / lambda Y ^ 4 +
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
  have hh := K.law.mean_global_error
    (fun nz => emptyProportion (modelListsPath Y η gut s nz))
    (fun nz => emptyProportion (arithList Y η gut s nz.1))
    (fun nz => modelError Y nz ∨ remainderCapping Y nz.1)
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _) (fun nz hnz hgood => by
      have hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
          (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y := by
        intro t ht
        by_contra h
        exact hgood (Or.inr ⟨t, ht, Nat.lt_of_not_ge h⟩)
      have hmodel : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t := by
        intro t
        by_contra h
        exact hgood (Or.inl ⟨t, h⟩)
      congr 1
      funext i
      exact model_list_eq_arith_list Y η gut s K nz hnz hdQ hdP hcover hPU hrest hmodel i)
  have hu := K.law.event_mass_or_le (modelError Y) (fun nz => remainderCapping Y nz.1)
  have hm : K.law.eventMass (modelError Y) ≤ 4 / lambda Y ^ 4 := by
    have heq : K.law.eventMass (modelError Y) =
        ∑' nz : ℕ × (Offset Y → ℕ),
          if (∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t)
          then K.law.mass nz else 0 := by
      unfold DiscreteDistribution.eventMass modelError
      apply tsum_congr
      intro nz
      by_cases h : ∃ t : Offset Y, meanCount Y nz.1 t.val ≠ nz.2 t <;>
        simp only [h, if_true, if_false]
    rw [heq]
    exact K.error
  have hc : K.law.eventMass (fun nz => remainderCapping Y nz.1) =
      ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact model_coupling_mean_n Y s K
      (fun n => if remainderCapping Y n then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  have hg := model_coupling_mean_n Y s K
    (fun n => emptyProportion (arithList Y η gut s n))
    (fun _ => empty_proportion_nonneg _) (fun _ => empty_proportion_le_one _)
  change |K.law.mean _ - K.law.mean _| ≤ K.law.eventMass _ at hh
  rw [hg] at hh
  rw [hc] at hu
  linarith [le_abs_self (K.law.mean (fun nz => emptyProportion (modelListsPath Y η gut s nz)) -
    ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (arithList Y η gut s n))]

/-- Complete inner lists as the actual cell test. -/
theorem full_arith_list_empty_proportion_eq (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithList Y η s n) =
      (∑ c ∈ cells (words Y η) (x0 Y) (ell Y),
        if innerMinusEmpty (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0) / J Y η := by
  rw [empty_proportion_eq_sum]
  apply congrArg (fun r : ℝ => r / (J Y η : ℝ))
  calc
    (∑ a : Fin (J Y η), if ReadField.hits (fullArithList Y η s n) a = 0
      then (1 : ℝ) else 0) = ∑ a : Fin (J Y η),
        if innerMinusEmpty (coverIndex ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1 n)
          (LPrime Y) ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.2
        then 1 else 0 := by
      apply sum_congr rfl
      intro a _
      have heq : ReadField.hits (fullArithList Y η s n) a = 0 ↔
          a ∈ emptyCells (fullArithList Y η s n) := by simp only [emptyCells, mem_filter, mem_univ, true_and]
      have hi := heq.trans (full_arith_list_empty_iff Y η s n a)
      by_cases hh : ReadField.hits (fullArithList Y η s n) a = 0
      · have hh' := hi.mp hh
        simp only [hh, hh', if_true]
      · have hh' := mt hi.mpr hh
        simp only [hh, hh', if_false]
    _ = _ := by
      simpa only [J, M] using sum_cells_encoding (words Y η) (x0 Y) (ell Y)
        (fun c => if innerMinusEmpty (coverIndex c.1 n) (LPrime Y) c.2 then (1 : ℝ) else 0)

theorem full_arith_list_empty_proportion_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (fullArithList Y η s n) ≤ cellTest emptyMinusIndicator Y η n +
      (∑ d ∈ words Y η, minusOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) / M Y η := by
  rw [full_arith_list_empty_proportion_eq]
  have hpoint := sum_le_sum (s := cells (words Y η) (x0 Y) (ell Y))
    (fun c _ => inner_minus_empty_indicator_le (coverIndex c.1 n) (LPrime Y) c.2)
  have hdiv := div_le_div_of_nonneg_right hpoint (Nat.cast_nonneg (J Y η))
  rw [sum_add_distrib, add_div] at hdiv
  apply hdiv.trans_eq
  congr 1
  simp only [cells, sum_product, minusOutsideCellTest, minusOutsideHits, ← sum_div, div_div,
    J, M, Nat.cast_mul, mul_comm]

/-- The full inner comparison sums exactly to the outer arithmetic average. -/
theorem full_arith_mean_le (Y η : ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s *
      ∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (fullArithList Y η s n)) ≤
      arithCellMean emptyMinusIndicator Y η + outsideMean Y η := by
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ∑ n ∈ probe Y, sampleWeight Y s n *
          (cellTest emptyMinusIndicator Y η n +
          (∑ d ∈ words Y η, minusOutsideCellTest (coverIndex d n) (LPrime Y) (x0 Y) (ell Y)) / M Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (full_arith_list_empty_proportion_le Y η s n) (sample_weight_nonneg Y s n))
    _ = _ := by
      rw [class_mean_eq_assembly]
      simp only [mul_add, sum_add_distrib, arithCellMean, outsideMean]
      congr 1
      simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]

/-- The actual arithmetic cell average after the fixed deletion decisions. -/
def retainedArithMean (Y η : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
    sampleWeight Y s n * emptyProportion (arithList Y η (goodClass Y) s n)

/-- Every bad initial class retains its weight and costs at most one. -/
theorem retained_empty_proportion_le (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ) :
    emptyProportion (arithList Y η (goodClass Y) s n) ≤
      emptyProportion (fullArithList Y η s n) +
      (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η := by
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    have hNat := empty_loss_arith_deletion Y η (goodClass Y) s n
    have hreal : ((emptyCells (arithList Y η (goodClass Y) s n)).card : ℝ) ≤
        ((emptyCells (fullArithList Y η s n)).card : ℝ) + deletionSum Y η s := by
      rw [← deletion_sum_eq_on_good_class Y η s hs]
      exact_mod_cast hNat
    unfold emptyProportion
    rw [← add_div]
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
  · simp only [hs, not_false_eq_true, if_true]
    have hdel : 0 ≤ deletionSum Y η s / (J Y η : ℝ) :=
      div_nonneg (deletionSum_nonneg Y η s) (Nat.cast_nonneg _)
    linarith [empty_proportion_nonneg (fullArithList Y η s n),
      empty_proportion_le_one (arithList Y η (goodClass Y) s n)]

theorem retained_arith_mean_le (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    retainedArithMean Y η ≤
      (∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * emptyProportion (fullArithList Y η s n)) +
      badClassMass Y + deletionMass Y η := by
  unfold retainedArithMean
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s * ∑ n ∈ probe Y,
        sampleWeight Y s n * (emptyProportion (fullArithList Y η s n) +
          (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η) := by
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (initial_weight_nonneg Y s)
      exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
        (retained_empty_proportion_le Y η s n) (sample_weight_nonneg Y s n))
    _ = _ := by
      have hs (s : Fin (Q Y)) :
          (∑ n ∈ probe Y, sampleWeight Y s n *
            (emptyProportion (fullArithList Y η s n) +
              (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η)) =
          (∑ n ∈ probe Y, sampleWeight Y s n * emptyProportion (fullArithList Y η s n)) +
            (if ¬goodClass Y s then 1 else 0) + deletionSum Y η s / J Y η := by
        simp only [mul_add, sum_add_distrib, ← sum_mul,
          model_coupling_sample_sum Y s (K s), one_mul]
      simp_rw [hs]
      simp only [mul_add, sum_add_distrib, badClassMass, deletionMass,
        ← mul_div_assoc, ← sum_div]

/-- Coupling costs are summed with the original class masses. -/
theorem kernel_field_le_retained_mean (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).empty ≤
      retainedArithMean Y η + 4 / lambda Y ^ 4 + restCapMass Y := by
  rw [kernel_field_empty_eq]
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((∑ n ∈ probe Y, sampleWeight Y s n *
          emptyProportion (arithList Y η (goodClass Y) s n)) + 4 / lambda Y ^ 4 +
          ∑ n ∈ probe Y, sampleWeight Y s n * (if remainderCapping Y n then 1 else 0)) := by
      exact sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (model_coupling_empty_comparison Y η (goodClass Y) s (K s) hdQ hdP hcover hPU)
        (initial_weight_nonneg Y s))
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, initial_weight_sum, one_mul, class_mean_eq_assembly]
      unfold retainedArithMean restCapMass
      congr 1
      apply sum_congr rfl
      intro n _
      congr 1
      by_cases h : ∃ t ∈ candidates Y, w Y <
        ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card <;>
        simp only [remainderCapping, h, if_true, if_false]

/-- Proposition: the complete finite arithmetic transfer.
None of the costs displayed on the right contains an assumed void
lower bound. The dilation set is restricted before applying the core.
-/
theorem recovery_finite (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y) :
    (kernelField Y η (goodClass Y) K).empty ≤
      arithCellMean emptyMinusIndicator Y η + outsideMean Y η + 4 / lambda Y ^ 4 +
        badClassMass Y + restCapMass Y + deletionMass Y η := by
  have hmodel := kernel_field_le_retained_mean Y η K hdQ hdP hcover hPU
  have hinnen := retained_arith_mean_le Y η K
  have haussen := full_arith_mean_le Y η
  linarith

/-- The complete arithmetic minus transfer with one common explicit
    threshold; no core contracts are needed for this step. -/
theorem recovery_threshold (η : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (kernelField Y η (goodClass Y) K).empty ≤
          arithCellMean emptyMinusIndicator Y η + ε := by
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨Ya, ha⟩ := outside_mean_threshold (ε / 5) hε5
  obtain ⟨Yk, _, hk⟩ := coupling_error_threshold (ε / 5) hε5
  obtain ⟨Yb, _, hb⟩ := bad_class_mass_threshold (ε / 5) hε5
  obtain ⟨Yr, _, hr⟩ := remainder_cap_mass_threshold (ε / 5) hε5
  obtain ⟨Yd, hd⟩ := deletion_mass_threshold η hη hη4.le (ε / 5) hε5
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (kernelField Y η (goodClass Y) K).empty ≤
          arithCellMean emptyMinusIndicator Y η + ε := by
    filter_upwards [eventually_ge_atTop Ya, eventually_ge_atTop Yk,
      eventually_ge_atTop Yb, eventually_ge_atTop Yr, eventually_ge_atTop Yd,
      lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
      eventually_p_le_window_upper] with Y hYa hYk hYb hYr hYd hlam hnu hPU
    intro K
    have hdsq : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hword
      exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hword)
        ((dilations_le hword).trans hdsq)
    have hdP : ∀ d ∈ words Y η, d ≤ P Y := by
      intro d hword
      exact (dilations_le hword).trans (hdsq.trans (D_sq_le_P hlam hnu))
    have hcover : ∀ d ∈ words Y η, ∀ p : ℕ,
        p.Prime → p ≤ P Y → p ∣ Q Y / d := by
      intro d hword p hp hpP
      exact prime_dvd_Q_div hlam hnu (dilations_pos hword)
        (dilations_le hword) (Nat.mem_primesLE.mpr ⟨hpP, hp⟩)
    have hfinite := recovery_finite Y η K hdQ hdP hcover hPU
    have haY := ha Y hYa η hη hη4.le
    have hkY := hk Y hYk
    have hbY := hb Y hYb
    have hrY := hr Y hYr
    have hdY := hd Y hYd
    linarith
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hready
  exact ⟨max 1 Y0, le_max_left _ _, fun Y hY => hY0 Y ((le_max_right _ _).trans hY)⟩

#print axioms model_coupling_empty_comparison
#print axioms recovery_finite
#print axioms recovery_threshold

end LambertDigits.Arithmetic.Model.MinusArray
