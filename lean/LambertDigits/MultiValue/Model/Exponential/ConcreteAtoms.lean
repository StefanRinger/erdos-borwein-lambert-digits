import LambertDigits.MultiValue.Model.Exponential.AtomScaleBounds
import LambertDigits.MultiValue.Model.Exponential.FullRowAtoms
import LambertDigits.MultiValue.Model.Exponential.RawMarginalization

/-! # The actual full-source multi-value atom from scale inequalities

The proof constructs the real-size
selection on each recorded complete-card fiber, applies the finite
exchange tower, and then removes the actual excluded-coordinate
conditioning by exact countable-source marginalization.
-/

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- the literal raw-protocol atom under the full
multi-class product Poisson law. All finite geometric and exchange
inputs are consequences of the actual selection and scale inequalities.
-/
theorem actual_raw_atom_of_scales {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (kappa c₀ : ℝ) (K : C.ActualAtomScales B Y P kappa c₀)
    (x₀ : C.Source Y) (word : JointWordAlphabet B (C.L Y) (C.D Y)) :
    weightedEventMass (C.reference Y)
      {x | C.actualRawProtocol Y s w P x = C.actualRawProtocol Y s w P x₀ ∧
        C.code hB Y s w x = word} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualRawProtocol Y s w P x = C.actualRawProtocol Y s w P x₀} *
        Real.exp (-C.score Y (C.actualPivotCounts Y s w P x₀)) := by
  have ha := C.pivotValue_one_lt P
  have ha₀ : 0 < (a P.pivot : ℝ) := lt_trans (by norm_num) ha
  have hH : 0 < P.H := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) K.height_large)
  have hμ : 0 < C.mean Y P.pivot := by nlinarith [K.height_square, K.height_large]
  have hγ : (d.coeff 1 : ℝ) ≠ 0 := exceptional_constant_ne_zero d
  let G := C.actualCellReadGeometry Y s w P hH
  let S := C.actualCardSelection Y s w P x₀
  let cards := C.actualFullCard Y s w P x₀
  let e := C.actualCellExponent Y s w P
  let ρ := C.actualMemberMantissa Y s w P
  let Δ := fun c : C.ActualCell Y P =>
    cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2
  let width := fun c : C.ActualCell Y P => P.rhoMin a * Real.log (a P.pivot : ℝ) * cellWidth kappa (Δ c)
  let countCap := fun c : C.ActualCell Y P =>
    4 * (Δ c : ℝ) * cellWidth kappa (Δ c) * ((2 * P.L0 + 1) ^ (rank - 1) : ℕ)
  let outside := (C.actualRawProtocol Y s w P x₀).2
  let outer := fullNormalizedOuter G (fun b => (a b : ℝ)) B (C.coefficient Y s w) outside
    (fun _ => (d.coeff 1 : ℝ))
  let pivotBound := fun i : Fin S.ordered.length =>
    P.rhoMax a * (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i)
  have hrhomax : 0 ≤ P.rhoMax a := (Real.rpow_pos_of_pos ha₀ _).le
  have htail : 0 ≤ P.tailFactor (a P.pivot) (C.J Y) := P.tailFactor_nonneg ha _
  have hsizebounds (i : Fin S.ordered.length) :=
    C.actualCardSelection_size_bounds Y s w P x₀ hH i
  have hgap (i : Fin S.ordered.length) :
      pivotBound i + S.hiddenBound (a P.pivot) (P.rhoMax a) (C.J Y) i <
      1 / |(d.coeff 1 : ℝ)| - (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)| := by
    have hp := Real.rpow_le_rpow_of_exponent_le ha.le (hsizebounds i).2
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hrhomax)
      (show 0 ≤ 1 + P.tailFactor (a P.pivot) (C.J Y) by linarith)
    apply lt_of_le_of_lt _ K.gap_bound
    convert hm using 1 <;>
      dsimp [pivotBound, RealCellSelection.hiddenBound, RealCellSelection.tailFactor,
        S, actualCardSelection, SelectionParameters.tailFactor] <;> ring
  have hwidth (i : Fin S.ordered.length) :
      ((1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)| +
        S.hiddenBound (a P.pivot) (P.rhoMax a) (C.J Y) i) /
          (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i) ≤ width (S.ordered.get i).1 := by
    have ht := real_normalized_target_bound ha (Nat.cast_pos.mpr hB) K.base_log
      (show 0 ≤ 1 / |(d.coeff 1 : ℝ)| by positivity) (C.L Y)
      (iota := (1 / (B : ℝ) ^ C.L Y) / |(d.coeff 1 : ℝ)|)
      (by ring_nf; exact le_rfl) (hsizebounds i).1
    have hn : (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i) ≠ 0 :=
      (Real.rpow_pos_of_pos ha₀ _).ne'
    have he : S.hiddenBound (a P.pivot) (P.rhoMax a) (C.J Y) i /
        (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i) =
        P.rhoMax a * P.tailFactor (a P.pivot) (C.J Y) := by
      dsimp [RealCellSelection.hiddenBound, RealCellSelection.tailFactor,
        S, actualCardSelection, SelectionParameters.tailFactor]
      field_simp
    rw [add_div, he]
    exact (add_le_add ht le_rfl).trans (K.width_bound (S.ordered.get i).1)
  have hfinite (htotal : 0 < ∑ σ : CellPermutations (C.ActualCellSites Y s w P),
      fullCellAssignmentProduct (C.ActualCellSites Y s w P) (C.mean Y)
        (fullCountOffset G P.angle P.center P.pivot) cards σ) :
      (∑ σ ∈ univ.filter (realRowWordTarget (C.ActualCellSites Y s w P) hB (C.L Y)
          Prod.fst (a P.pivot) S.sizeOf ρ outer (fun _ => (d.coeff 1 : ℝ)) word),
        fullCellAssignmentProduct (C.ActualCellSites Y s w P) (C.mean Y)
          (fullCountOffset G P.angle P.center P.pivot) cards σ) /
        (∑ σ : CellPermutations (C.ActualCellSites Y s w P),
          fullCellAssignmentProduct (C.ActualCellSites Y s w P) (C.mean Y)
            (fullCountOffset G P.angle P.center P.pivot) cards σ) ≤
        C.theta Y ^ S.ordered.length := by
    apply S.full_selected_word_probability_le (width := width) (countCap := countCap)
      (pivotBound := pivotBound) (ρmax := P.rhoMax a) (N := C.J Y)
      Prod.fst hB (C.L Y) ha P.theta (C.mean Y)
      P.center (C.mean_nonneg Y) hμ K.height_large (by change (16 : ℝ) ≤ (P.L0 : ℝ); exact_mod_cast K.radius_large)
      K.height_square K.pivot_bulk P.angle (fun _ u => (u.val : ℕ)) cards
      (fun _ _ => rfl)
    · intro c u
      have hc := ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).1
      simpa only [S, actualCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast] using hc
    · intro c u hu
      exact (mem_filter.mp hu).2
    · exact C.actualCardSelection_grid Y s w P x₀
    · exact C.actualCardSelection_base_injective Y s w P x₀ hH
    · exact hrhomax
    · intro c u
      exact (C.actualMemberMantissa_pos Y s w P c u).le
    · intro c u
      exact (C.actualMemberMantissa_bounds Y s w P K.theta_nonneg c u).2.le
    · intro _
      exact hγ
    · exact C.actualCardSelection_reserve_card_le Y s w P x₀ hH
    · intro c
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)
    · exact hgap
    · intro i u
      exact (mul_le_mul_of_nonneg_left
        (C.actualMemberMantissa_bounds Y s w P K.theta_nonneg _ u).2.le
        (Real.rpow_pos_of_pos ha₀ _).le).trans_eq (mul_comm _ _)
    · exact hwidth
    · intro c u v huv
      exact C.actualMemberMantissa_interval_count_le Y s w P K.angle_pos K.theta_nonneg
        K.theta_pivot K.kappa_ge_two K.c_pos K.finite_type c ha (K.window_large c) u v huv
    · exact K.probability_pos.le
    · intro c
      exact K.threshold_pos
    · exact K.budget_bound
    · exact htotal
  have hraw := full_actual_row_fiber_joint_le_of_tower_bound G
    (values := fun b => (a b : ℝ)) (theta := P.theta) (mean := C.mean Y)
    (angle := P.angle) (pivot := P.pivot)
    (fun b => by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (d.two_le_value b))
    (C.mean_nonneg Y) hB (C.L Y) K.theta_pivot K.class_logs K.base_log
    P.center e cards (C.coefficient Y s w) (fun _ => (d.coeff 1 : ℝ)) (fun _ => hγ)
    (fun c u => (C.actualCellExponent_spec Y s w P c u).1)
    outside word (C.theta Y ^ S.ordered.length) hfinite
  rw [C.actualPivotScore_pow Y s w P x₀ K.probability_pos] at hraw
  exact hraw

/-- the complete raw protocol is marginalized to
the actual finite pivot record, with no conditional-probability premise.
-/
theorem actual_local_atom_of_scales {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (kappa c₀ : ℝ) (K : C.ActualAtomScales B Y P kappa c₀)
    (word : JointWordAlphabet B (C.L Y) (C.D Y)) (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {x | C.code hB Y s w x = word ∧ C.actualPivotCounts Y s w P x = e} ≤
      weightedEventMass (C.reference Y) {x | C.actualPivotCounts Y s w P x = e} *
        Real.exp (-C.score Y e) := by
  apply C.actual_pivots_marginal_of_raw_atoms hB Y s w P word _ e
  intro x₀
  exact C.actual_raw_atom_of_scales hB Y s w P kappa c₀ K x₀ word

#print axioms actual_raw_atom_of_scales
#print axioms actual_local_atom_of_scales

end LambertDigits.MultiValue.Model.Exponential.ModelData
