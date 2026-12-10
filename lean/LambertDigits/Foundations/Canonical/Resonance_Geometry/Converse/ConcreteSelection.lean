import LambertDigits.Resonance.Geometry.Converse.GlobalTowerRemainder
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcretePivots
import LambertDigits.Resonance.Geometry.Converse.AtomConstants

/-! The global selection and its exact tail on the actual member read sites. -/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace CellReadGeometry

variable {ι J D : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
  [Fintype ι] [DecidableEq ι]
  {A : J → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
  {N : ℕ} (G : CellReadGeometry A D ι N)

theorem rowCards_card_le (row : D) : (towerRowCards A G.owner row).card ≤ N := by
  calc
    _ = Fintype.card ↥(towerRowCards A G.owner row) := (Fintype.card_coe _).symm
    _ = Fintype.card {j : ↥(Ioc 0 N) // G.site row j ∈ cellSiteMask A G.loc} :=
      Fintype.card_congr (G.memberReadEquiv row)
    _ ≤ Fintype.card ↥(Ioc 0 N) := Fintype.card_subtype_le _
    _ = N := by simp

end CellReadGeometry

namespace ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

def actualCardSelection (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) :
    CellSelection (C.ActualCellSites Y s w angle vbar L0) where
  base := fun c => (poissonCellHeight (C.mean Y) : ℤ) * (c.2 : ℤ)
  height := C.actualCellHeight Y s w angle vbar L0 x
  label := fun _ u => (u.val : ℕ)
  H := poissonCellHeight (C.mean Y)
  k := k
  L0 := L0
  threshold := fun _ => τ

theorem actualCardSelection_length (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) :
    (C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.length =
      ∑ r : C.Dilation Y, C.actualRowPivotCount Y s w angle vbar L0 k τ x r := by
  rw [CellSelection.ordered_length_pivots]
  change (∑ c : C.ActualCell Y angle, C.actualCellPivotCount Y s w angle vbar L0 k τ x c) = _
  rw [Fintype.sum_prod_type]
  rfl

theorem actualCardSelection_grid (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x : C.Source Y) (c : C.ActualCell Y angle) :
    ((C.actualCardSelection Y s w angle vbar L0 k τ x).H : ℤ) ∣
      (C.actualCardSelection Y s w angle vbar L0 k τ x).base c := dvd_mul_right _ _

theorem actualCardSelection_base_injective (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x : C.Source Y)
    (hH : 0 < poissonCellHeight (C.mean Y))
    (c c' : C.ActualCell Y angle) (hrow : c.1 = c'.1)
    (hbase : (C.actualCardSelection Y s w angle vbar L0 k τ x).base c =
      (C.actualCardSelection Y s w angle vbar L0 k τ x).base c') : c = c' := by
  apply Prod.ext hrow
  apply Subtype.ext
  have hHz : (poissonCellHeight (C.mean Y) : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hH)
  exact mul_left_cancel₀ hHz hbase

theorem actualCardSelection_reserve_card_le (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x : C.Source Y)
    (hH : 0 < poissonCellHeight (C.mean Y))
    (i : Fin (C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.length) :
    ((C.actualCardSelection Y s w angle vbar L0 k τ x).rowReserve Prod.fst i).card ≤ C.J Y := by
  let G := C.actualCellReadGeometry Y s w angle vbar L0 hH
  exact (card_le_card inter_subset_left).trans
    (G.rowCards_card_le ((C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.get i).1.1)

theorem actualCardSelection_height_bounds (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x : C.Source Y)
    (hH : 0 < poissonCellHeight (C.mean Y))
    (i : Fin (C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.length) :
    -angle * (C.L Y : ℝ) + 2 * C.mean Y ≤
        ((C.actualCardSelection Y s w angle vbar L0 k τ x).heightOf
          ((C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.get i) : ℝ) ∧
      ((C.actualCardSelection Y s w angle vbar L0 k τ x).heightOf
          ((C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.get i) : ℝ) ≤
        -4 * (poissonCellHeight (C.mean Y) : ℝ) := by
  let S := C.actualCardSelection Y s w angle vbar L0 k τ x
  let v := S.ordered.get i
  have hsel := (S.mem_ordered v).mp (S.ordered.get_mem i)
  have hb := S.selected_height_bounds hsel
  have hcell := (mem_paperCellNumbers_iff hH (v.1.2 : ℤ)).mp v.1.2.property
  have hb₁ : (S.base v.1 : ℝ) ≤ (S.heightOf v : ℝ) := by exact_mod_cast hb.1
  have hb₂ : (S.heightOf v : ℝ) + (k : ℝ) + 1 ≤
      (S.base v.1 : ℝ) + (poissonCellHeight (C.mean Y) : ℝ) := by exact_mod_cast hb.2
  have hbase : (S.base v.1 : ℝ) = gridCellLower (poissonCellHeight (C.mean Y)) v.1.2 := by
    simp only [S, actualCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast]
  rw [hbase] at hb₁ hb₂
  have hk : (0 : ℝ) ≤ k := by positivity
  exact ⟨hcell.1.trans hb₁, by linarith [hcell.2]⟩

theorem actualMemberMantissa_profile_eq (Y s : ℕ) (w : C.Remainder Y s)
    (angle : ℝ) (vbar : ℤ) (L0 : ℕ) (c : C.ActualCell Y angle)
    (u : C.ActualCellSites Y s w angle vbar L0 c) :
    powerMantissaValue a angle (fun _ => C.actualCellExponent Y s w angle vbar L0 c u - vbar)
      (u.val : ℕ) =
    powerMantissaValue a angle (C.actualCellExponentProfile Y s w angle vbar L0 c) (u.val : ℕ) := by
  unfold powerMantissaValue
  rw [C.actualCellExponentProfile_spec]

theorem actualCardSelection_hidden_le (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ)
    (vbar : ℤ) (L0 k : ℕ) (τ : ℝ) (x : C.Source Y)
    (hH : 0 < poissonCellHeight (C.mean Y)) (ha : 1 < (a : ℝ))
    (i : Fin (C.actualCardSelection Y s w angle vbar L0 k τ x).ordered.length)
    (σ : CellPermutations (C.ActualCellSites Y s w angle vbar L0)) :
    let S := C.actualCardSelection Y s w angle vbar L0 k τ x
    towerHiddenValue (C.ActualCellSites Y s w angle vbar L0) Prod.fst (a : ℝ) S.heightOf
      (fun c u => powerMantissaValue a angle
        (fun _ => C.actualCellExponent Y s w angle vbar L0 c u - vbar) (u.val : ℕ))
      (S.opened i) (S.ordered.get i) σ ≤
      atomRhoMax a L0 * (a : ℝ) ^ S.heightOf (S.ordered.get i) *
        ((a : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / (1 - (a : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
          (C.J Y : ℝ) * (a : ℝ) ^ (-(poissonCellHeight (C.mean Y) : ℤ))) := by
  dsimp only
  let S := C.actualCardSelection Y s w angle vbar L0 k τ x
  apply S.hidden_value_le Prod.fst
    (C.actualCardSelection_grid Y s w angle vbar L0 k τ x)
    (C.actualCardSelection_base_injective Y s w angle vbar L0 k τ x hH)
    ha (Real.rpow_nonneg (by linarith : 0 ≤ (a : ℝ)) _) _ ?_ i σ (C.J Y)
    (C.actualCardSelection_reserve_card_le Y s w angle vbar L0 k τ x hH i)
  intro c u
  rw [C.actualMemberMantissa_profile_eq]
  exact (C.actualCellMantissa_bounds Y s w angle vbar L0 ha c _).2

#print axioms actualCardSelection_length
#print axioms actualCardSelection_height_bounds
#print axioms actualCardSelection_hidden_le

end ExponentialData
end
end LambertDigits.Resonance.Geometry.Converse
