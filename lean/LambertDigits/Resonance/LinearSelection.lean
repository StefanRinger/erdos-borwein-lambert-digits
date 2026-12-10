import LambertDigits.Resonance.LinearInterface
import LambertDigits.MultiValue.Model.Exponential.PaperSelection
import LambertDigits.MultiValue.Model.Exponential.ConcreteSelection
import LambertDigits.MultiValue.Model.Exponential.AdaptiveSelection

/-! # Selecting complete cards on clean sites -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

/-- This auxiliary coefficient encodes eligibility for the geometric selection.
The word itself is evaluated by the given site function. -/
def masked (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) (B : ℕ) (θ : ℕ → ℝ) : ModelData d :=
  { neutralPaperData d B θ with
    coefficient := fun Y s w r j =>
      if SiteMember d B θ (zeroPaperSelection d B θ) Y s w
          (MembershipParameters.center d Y) (L0 d Y) r j then
        (d.coeff 1 : ℝ) * ∏ b, (2 : ℝ) ^
          (siteRecord d B θ (zeroPaperSelection d B θ) Y s w r j).outsideClassCount b
      else 0 }

variable (C : ModelData d) (Y s : ℕ) (w : C.Remainder Y s) (P : SelectionParameters 2)
  (x : C.Source Y)

def eligible (q : MultiCard P.pivot) : Prop :=
  IsTypicalCard P.theta (C.mean Y) P.L0 P.H q ∧ Mark (C.mean Y 0) P.L0 q

def selection : RealCellSelection (C.ActualCellSites Y s w P) :=
  { C.actualCardSelection Y s w P x with
    members := fun c => univ.filter (fun u =>
      eligible C Y P (C.actualFullCard Y s w P x c u)) }

def cellCount (c : C.ActualCell Y P) : ℕ :=
  realCellPivotCount ((selection C Y s w P x).members c) ((selection C Y s w P x).size c)
    (gridCellLower P.H c.2) P.H P.gap P.L0 P.blocks P.threshold

def rowCount (r : C.Dilation Y) : ℕ :=
  ∑ c : ↥(C.actualCellNumbers Y P), cellCount C Y s w P x (r, c)

theorem rowCount_le (r : C.Dilation Y) : rowCount C Y s w P x r ≤ C.J Y := by
  by_cases hH : 0 < P.H
  · have hdisj : (C.actualCellNumbers Y P : Set ℤ).PairwiseDisjoint
        (C.actualCellMembers Y s w P r) := by
      intro c _ c' _ hne
      exact (C.actualCellWindow_disjoint Y P hH hne).mono (filter_subset _ _) (filter_subset _ _)
    refine le_trans (b := ∑ c : ↥(C.actualCellNumbers Y P),
      (C.actualCellMembers Y s w P r c).card) (sum_le_sum ?_) ?_
    · intro c _
      exact (realCellPivotCount_le_card _ _ _ _ _ _ _ _ P.gap_pos.le (Nat.cast_nonneg _)).trans
        ((card_le_univ _).trans_eq (by simp))
    · rw [sum_coe_sort (C.actualCellNumbers Y P) (fun c => (C.actualCellMembers Y s w P r c).card),
        ← card_biUnion hdisj]
      simpa using card_le_univ ((C.actualCellNumbers Y P).biUnion (C.actualCellMembers Y s w P r))
  · have : IsEmpty ↥(C.actualCellNumbers Y P) := ⟨fun c => by
      have hc := c.property
      simp [ModelData.actualCellNumbers, paperCellNumbers, show P.H = 0 by omega] at hc⟩
    simp [rowCount]

def pivots : C.PivotRecord Y :=
  fun r => ⟨rowCount C Y s w P x r, Nat.lt_succ_of_le (rowCount_le C Y s w P x r)⟩

def pivot (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) (B : ℕ) (θ : ℕ → ℝ)
    (params : ℕ → SelectionParameters 2) : PaperSelection d B θ :=
  finiteSelectionOnProtocol d B θ (fun Y s w x => pivots (masked d B θ) Y s w (params Y) x)

theorem pivots_eq {x y : C.Source Y}
    (he : C.actualRawProtocol Y s w P x = C.actualRawProtocol Y s w P y) :
    pivots C Y s w P x = pivots C Y s w P y := by
  have hm := congrArg Prod.fst he
  rw [C.actualRawProtocol_card_multisets, C.actualRawProtocol_card_multisets] at hm
  funext r
  apply Fin.ext
  change rowCount C Y s w P x r = rowCount C Y s w P y r
  apply sum_congr rfl
  intro c _
  exact realCellPivotCount_eq_of_valueMultiset_eq _ _ (congrFun hm (r, c))
    (eligible C Y P) (cardSize P.theta P.center) _ _ _ _ _ _

local notation "S" => selection C Y s w P x

theorem selection_length :
    (S).ordered.length = ∑ r : C.Dilation Y, rowCount C Y s w P x r := by
  rw [RealCellSelection.ordered_length_pivots]
  have he : (∑ c : C.ActualCell Y P, cellCount C Y s w P x c) =
      ∑ r : C.Dilation Y, rowCount C Y s w P x r := Fintype.sum_prod_type _
  rw [← he]
  apply sum_congr rfl
  intro c _
  simp only [cellCount, selection, ModelData.actualCardSelection, gridCellLower,
    Int.cast_mul, Int.cast_natCast]

theorem pivotScore_pow (hθ : 0 < C.theta Y) :
    C.theta Y ^ (S).ordered.length = Real.exp (-C.score Y (pivots C Y s w P x)) := by
  simp only [ModelData.score, pivots, ← Nat.cast_sum, ← selection_length C Y s w P x,
    one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hθ]

theorem selection_bounds (hH : 0 < P.H) (i : Fin (S).ordered.length) :
    -P.angle * (C.L Y : ℝ) + 2 * P.totalMean (C.mean Y) ≤ (S).sizeOf ((S).ordered.get i) ∧
      (S).sizeOf ((S).ordered.get i) ≤ -4 * (P.H : ℝ) := by
  let v := (S).ordered.get i
  have hb := (S).selected_size_bounds (((S).mem_ordered v).mp ((S).ordered.get_mem i))
  have hc := (mem_paperCellNumbers_iff hH (v.1.2 : ℤ)).mp v.1.2.property
  have he : ((S).base v.1 : ℝ) = gridCellLower P.H v.1.2 := by
    simp only [selection, ModelData.actualCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast]
  rw [he] at hb
  change _ ≤ (S).sizeOf v ∧ (S).sizeOf v + P.gap < _ + (P.H : ℝ) at hb
  exact ⟨hc.1.trans hb.1, by linarith [hc.2, P.gap_pos]⟩

end LambertDigits.Resonance.Lattice.Linear
