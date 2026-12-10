import LambertDigits.MultiValue.Model.Pisot.AtomScaleBounds
import LambertDigits.MultiValue.Model.Exponential.RawMarginalization

/-! Full signed multi-value cube atoms from the genuine finite selection. -/
noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.MultiValue.Model.Exponential
open scoped Classical
namespace LambertDigits.MultiValue.Model.Pisot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)
variable {q : ℕ} {Φ : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} {v : Fin q → ℝ}
variable {grid : ℕ} {hgrid : 0 < grid}
variable (G : CubeExchangeGeometry Φ β v grid hgrid)
variable {I : Type} [Fintype I] [DecidableEq I]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The full card protocol records all excluded signed class counts. -/
def actualFullRawProtocol (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (embedding : C.ReadOffset Y ↪ I) :=
  fullCardProtocol (pivot := P.pivot) (C.ActualCellSites Y s w P)
    (fun t => embedding (C.actualCellLocation Y s w P t))
    (fun _ u => siteOffset P.angle (P.center P.pivot) (u.val : ℕ))

/-- The literal full signed cube words, including the contracting point. -/
def actualFullCubeWords (Y s : ℕ) (w : C.Remainder Y s) (P : CellParameters rank)
    (hH : 0 < P.H) (embedding : C.ReadOffset Y ↪ I) (partition : Fin q → ℝ)
    (outerPoint : FullOutsideCounts (rank := rank) (C.ActualCellSites Y s w P)
      (fun t => embedding (C.actualCellLocation Y s w P t)) → C.Dilation Y → Fin q → ℝ)
    (x : I × Fin rank → ℕ) : C.Dilation Y → Fin (C.L Y) → Fin q → Fin grid :=
  fullCellCubeWords (liftCellReadGeometry (C.actualCellReadGeometry Y s w P hH) embedding)
    Φ v grid hgrid partition (C.L Y) (fun b => (a b : ℝ)) β
    (C.coefficient Y s w) outerPoint x

/-- the literal raw-protocol atom under the full
multi-class product Poisson law. All finite geometric and exchange
inputs are consequences of the actual selection and scale inequalities.
-/
theorem actual_full_raw_cube_atom_of_scales
    (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (kappa c₀ : ℝ) (K : ActualCubeAtomScales C G Y P kappa c₀)
    (embedding : C.ReadOffset Y ↪ I) (x₀ : I × Fin rank → ℕ)
    (partition : Fin q → ℝ)
    (outerPoint : FullOutsideCounts (rank := rank) (C.ActualCellSites Y s w P)
      (fun t => embedding (C.actualCellLocation Y s w P t)) → C.Dilation Y → Fin q → ℝ)
    (word : C.Dilation Y → Fin (C.L Y) → Fin q → Fin grid) :
    weightedEventMass (poissonProductWeight (fun tb : I × Fin rank => C.mean Y tb.2))
      {x | actualFullRawProtocol C Y s w P embedding x = actualFullRawProtocol C Y s w P embedding x₀ ∧
        actualFullCubeWords (Φ := Φ) (β := β) (v := v) (hgrid := hgrid) C
          Y s w P (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) K.height_large))
          embedding partition outerPoint x = word} ≤
      weightedEventMass (poissonProductWeight (fun tb : I × Fin rank => C.mean Y tb.2))
        {x | actualFullRawProtocol C Y s w P embedding x = actualFullRawProtocol C Y s w P embedding x₀} *
        Real.exp (-C.score Y (C.actualPivotCounts Y s w P (fun tb => x₀ (embedding tb.1, tb.2)))) := by
  have ha := C.pivotValue_one_lt P
  have ha₀ : 0 < (a P.pivot : ℝ) := lt_trans (by norm_num) ha
  have hH : 0 < P.H := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) K.height_large)
  have hμ : 0 < C.mean Y P.pivot := by nlinarith [K.height_square, K.height_large]
  have hγ : (d.coeff 1 : ℝ) ≠ 0 := exceptional_constant_ne_zero d
  let Read := liftCellReadGeometry (C.actualCellReadGeometry Y s w P hH) embedding
  let x₀f : C.Source Y := fun tb => x₀ (embedding tb.1, tb.2)
  let S := C.actualCardSelection Y s w P x₀f
  let cards := C.actualFullCard Y s w P x₀f
  let e := C.actualCellExponent Y s w P
  let ρ := C.actualMemberMantissa Y s w P
  let Δ := fun c : C.ActualCell Y P =>
    cellWindowLength P.angle (P.effectiveMean (C.mean Y)) (P.center P.pivot) P.H c.2
  let width := fun c : C.ActualCell Y P => P.rhoMin a * Real.log (a P.pivot : ℝ) * cellWidth kappa (Δ c)
  let countCap := fun c : C.ActualCell Y P =>
    4 * (Δ c : ℝ) * cellWidth kappa (Δ c) * ((2 * P.L0 + 1) ^ (rank - 1) : ℕ)
  let outside := (actualFullRawProtocol C Y s w P embedding x₀).2
  let outer := fullNormalizedOuter Read (fun b => (a b : ℝ)) β (C.coefficient Y s w) outside
    (fun _ => (d.coeff 1 : ℝ))
  let pivotBound := fun i : Fin S.ordered.length =>
    P.rhoMax a * (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i)
  have hrhomax : 0 ≤ P.rhoMax a := (Real.rpow_pos_of_pos ha₀ _).le
  have htail : 0 ≤ P.tailFactor (a P.pivot) (C.J Y) := P.tailFactor_nonneg ha _
  have hsizebounds (i : Fin S.ordered.length) :=
    C.actualCardSelection_size_bounds Y s w P x₀f hH i
  have hgap (i : Fin S.ordered.length) :
      pivotBound i + S.hiddenBound (a P.pivot) (P.rhoMax a) (C.J Y) i <
      G.gap / |(d.coeff 1 : ℝ)| := by
    have hp := Real.rpow_le_rpow_of_exponent_le ha.le (hsizebounds i).2
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hrhomax)
      (show 0 ≤ 1 + P.tailFactor (a P.pivot) (C.J Y) by linarith)
    apply lt_of_le_of_lt _ K.gap_bound
    convert hm using 1 <;>
      dsimp [pivotBound, RealCellSelection.hiddenBound, RealCellSelection.tailFactor,
        S, ModelData.actualCardSelection, SelectionParameters.tailFactor] <;> ring
  have hwidth (i : Fin S.ordered.length) :
      ((G.width / β ^ C.L Y) / |(d.coeff 1 : ℝ)| +
        S.hiddenBound (a P.pivot) (P.rhoMax a) (C.J Y) i) /
          (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i) ≤ width (S.ordered.get i).1 := by
    have ht := real_normalized_target_bound ha K.base_pos K.base_log
      (show 0 ≤ G.width / |(d.coeff 1 : ℝ)| from div_nonneg G.width_pos.le (abs_nonneg _)) (C.L Y)
      (iota := (G.width / β ^ C.L Y) / |(d.coeff 1 : ℝ)|)
      (by ring_nf; exact le_rfl) (hsizebounds i).1
    have hn : (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i) ≠ 0 :=
      (Real.rpow_pos_of_pos ha₀ _).ne'
    have he : S.hiddenBound (a P.pivot) (P.rhoMax a) (C.J Y) i /
        (a P.pivot : ℝ) ^ S.sizeOf (S.ordered.get i) =
        P.rhoMax a * P.tailFactor (a P.pivot) (C.J Y) := by
      dsimp [RealCellSelection.hiddenBound, RealCellSelection.tailFactor,
        S, ModelData.actualCardSelection, SelectionParameters.tailFactor]
      field_simp
    rw [add_div, he]
    exact (add_le_add ht le_rfl).trans (K.width_bound (S.ordered.get i).1)
  have hfinite (htotal : 0 < ∑ σ : CellPermutations (C.ActualCellSites Y s w P),
      fullCellAssignmentProduct (C.ActualCellSites Y s w P) (C.mean Y)
        (fullCountOffset Read P.angle P.center P.pivot) cards σ) :
      (∑ σ ∈ univ.filter (realRowCubeTarget (C.ActualCellSites Y s w P) Φ v grid hgrid partition (C.L Y)
          Prod.fst (a P.pivot) S.sizeOf ρ outer (fun _ => (d.coeff 1 : ℝ)) (outerPoint outside) word),
        fullCellAssignmentProduct (C.ActualCellSites Y s w P) (C.mean Y)
          (fullCountOffset Read P.angle P.center P.pivot) cards σ) /
        (∑ σ : CellPermutations (C.ActualCellSites Y s w P),
          fullCellAssignmentProduct (C.ActualCellSites Y s w P) (C.mean Y)
            (fullCountOffset Read P.angle P.center P.pivot) cards σ) ≤
        C.theta Y ^ S.ordered.length := by
    apply full_selected_cube_probability_le S (width := width) (countCap := countCap)
      (pivotBound := pivotBound) (ρmax := P.rhoMax a) (N := C.J Y)
      Prod.fst G (C.L Y) K.wordLength_pos partition ha P.theta (C.mean Y)
      P.center (C.mean_nonneg Y) hμ K.height_large (by change (16 : ℝ) ≤ (P.L0 : ℝ); exact_mod_cast K.radius_large)
      K.height_square K.pivot_bulk P.angle (fun _ u => (u.val : ℕ)) cards
      (fun _ _ => rfl)
    · intro c u
      have hc := ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).1
      simpa only [S, ModelData.actualCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast] using hc
    · intro c u hu
      exact (mem_filter.mp hu).2
    · exact C.actualCardSelection_grid Y s w P x₀f
    · exact C.actualCardSelection_base_injective Y s w P x₀f hH
    · exact hrhomax
    · intro c u
      exact (C.actualMemberMantissa_pos Y s w P c u).le
    · intro c u
      exact (C.actualMemberMantissa_bounds Y s w P K.theta_nonneg c u).2.le
    · intro _
      exact hγ
    · exact C.actualCardSelection_reserve_card_le Y s w P x₀f hH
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
  have hraw := full_cube_fiber_joint_le_of_tower_bound Read Φ v grid hgrid partition (C.L Y)
    (values := fun b => (a b : ℝ)) (theta := P.theta) (mean := C.mean Y)
    (angle := P.angle) (pivot := P.pivot)
    (fun b => by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (d.two_le_value b))
    (C.mean_nonneg Y) K.base_pos K.theta_pivot K.class_logs K.base_log
    P.center e cards (C.coefficient Y s w) (fun _ => (d.coeff 1 : ℝ)) (fun _ => hγ)
    (fun c u => (C.actualCellExponent_spec Y s w P c u).1)
    outerPoint outside word (C.theta Y ^ S.ordered.length) hfinite
  rw [C.actualPivotScore_pow Y s w P x₀f K.probability_pos] at hraw
  exact hraw

/-- The selected finite record is invariant on the genuine full signed fiber. -/
theorem actualPivotCounts_eq_of_fullRawProtocol
    (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (embedding : C.ReadOffset Y ↪ I) {x y : I × Fin rank → ℕ}
    (he : actualFullRawProtocol C Y s w P embedding x =
      actualFullRawProtocol C Y s w P embedding y) :
    C.actualPivotCounts Y s w P (fun tb => x (embedding tb.1, tb.2)) =
      C.actualPivotCounts Y s w P (fun tb => y (embedding tb.1, tb.2)) := by
  have hm := congrArg Prod.fst he
  change (fun c => valueMultiset
      (C.actualFullCard Y s w P (fun tb => x (embedding tb.1, tb.2)) c)) =
    (fun c => valueMultiset
      (C.actualFullCard Y s w P (fun tb => y (embedding tb.1, tb.2)) c)) at hm
  funext r
  apply Fin.ext
  change C.actualRowPivotCount Y s w P (fun tb => x (embedding tb.1, tb.2)) r =
    C.actualRowPivotCount Y s w P (fun tb => y (embedding tb.1, tb.2)) r
  apply sum_congr rfl
  intro c hc
  exact realCellPivotCount_eq_of_valueMultiset_eq _ _ (congrFun hm (r, c)) _ _ _ _ _ _ _ _

/-- exact marginalization of all unbounded full-card
fibers leaves the true joint cube atom and the finite selected record.
-/
theorem actual_full_cube_atom_of_scales
    (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters rank)
    (kappa c₀ : ℝ) (K : ActualCubeAtomScales C G Y P kappa c₀)
    (embedding : C.ReadOffset Y ↪ I) (partition : Fin q → ℝ)
    (outerPoint : FullOutsideCounts (rank := rank) (C.ActualCellSites Y s w P)
      (fun t => embedding (C.actualCellLocation Y s w P t)) → C.Dilation Y → Fin q → ℝ)
    (word : C.Dilation Y → Fin (C.L Y) → Fin q → Fin grid) (record : C.PivotRecord Y) :
    weightedEventMass (poissonProductWeight (fun tb : I × Fin rank => C.mean Y tb.2))
      {x | actualFullCubeWords (Φ := Φ) (β := β) (v := v) (hgrid := hgrid) C
          Y s w P (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) K.height_large))
          embedding partition outerPoint x = word ∧
        C.actualPivotCounts Y s w P (fun tb => x (embedding tb.1, tb.2)) = record} ≤
      weightedEventMass (poissonProductWeight (fun tb : I × Fin rank => C.mean Y tb.2))
        {x | C.actualPivotCounts Y s w P (fun tb => x (embedding tb.1, tb.2)) = record} *
        Real.exp (-C.score Y record) := by
  apply raw_fiber_marginal_le
    (hasSum_poissonProductWeight (fun tb : I × Fin rank => C.mean_nonneg Y tb.2)).summable
    (actualFullRawProtocol C Y s w P embedding)
    (actualFullCubeWords (Φ := Φ) (β := β) (v := v) (hgrid := hgrid) C Y s w P
      (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) K.height_large))
      embedding partition outerPoint)
    (fun x => C.actualPivotCounts Y s w P (fun tb => x (embedding tb.1, tb.2)))
    (fun x y he => actualPivotCounts_eq_of_fullRawProtocol C Y s w P embedding he)
    (fun e => Real.exp (-C.score Y e)) word _ record
  intro x₀
  exact actual_full_raw_cube_atom_of_scales C G Y s w P kappa c₀ K embedding x₀
    partition outerPoint word

#print axioms actual_full_raw_cube_atom_of_scales
#print axioms actualPivotCounts_eq_of_fullRawProtocol
#print axioms actual_full_cube_atom_of_scales
end LambertDigits.MultiValue.Model.Pisot
