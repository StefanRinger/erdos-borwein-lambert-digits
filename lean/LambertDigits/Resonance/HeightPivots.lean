import LambertDigits.Resonance.HeightCards
import LambertDigits.Resonance.CoverageRecords
import LambertDigits.Resonance.CoverageSelection
import LambertDigits.Resonance.CoverageMask
import LambertDigits.Resonance.CoverageProbabilities
import LambertDigits.MultiValue.Model.Exponential.PaperSelection

/-! # Exact-height selection on the shared finite remainder protocol -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

variable {a : Fin 1 → ℕ}

namespace Grid
variable (P : Grid) {d : MultiValueData a} (C : ModelData d)
  (Y s : ℕ) (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 1 (C.D Y))
  (center : Fin 1 → ℤ) (x : C.Source Y) (r : C.Dilation Y)

def actualSize (j : ↥(Ioc 0 (C.J Y))) : ℝ :=
  (P.t : ℝ) * (((C.rowSource Y s r x) (j,0) : ℝ) + (W r j).outsideClassCount 0) -
    (j : ℕ) * (P.r : ℝ)

theorem countCell_eq (u : ↥(P.cells (C.L Y))) :
    P.countCell C Y s W center x (r,u) =
      realCellPivotCount (P.members s r u (W r) center) (P.actualSize C Y s W x r)
        (P.b u) P.H P.k P.width P.blocks P.threshold := by
  have he := realCellPivotCount_typical_subtype (P.members s r u (W r) center)
    (P.actualSize C Y s W x r) (fun _ => True) id
    (P.b u) P.H P.k P.width P.blocks P.threshold
  simp only [filter_true,id_eq] at he
  rw [← he, countCell]
  congr 1
  funext j
  exact (P.strip C Y s W center (r,u)).actual_size j
    (fun i => x (C.site Y s r j.val, i))

theorem modelCount_le_countCell (u : ↥(P.cells (C.L Y))) :
    P.modelCount u (P.members s r u (W r) center)
      (fun j z => some (cardSize P.t P.r (center 0) j (z 0)))
      (fun v => modelReserve (P.b v) P.H P.t P.L₀) (C.rowSource Y s r x) ≤
    P.countCell C Y s W center x (r,u) := by
  rw [P.countCell_eq C Y s W center x r u]
  apply P.modelCount_le_realCellPivotCount
  intro j hj n hn
  obtain rfl := Option.some.inj hn
  have hdev : |((W r j).outsideClassCount 0 : ℝ) - (center 0 : ℝ)| ≤ (P.L₀ : ℝ) := by
    exact_mod_cast (mem_filter.mp hj).2.2 0
  simp only [actualSize, cardSize, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add,
    sub_sub_sub_cancel_right, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, Nat.abs_cast]
  have h := mul_le_mul_of_nonneg_left hdev (Nat.cast_nonneg P.t)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) P.t) (Nat.cast_nonneg (α := ℝ) P.L₀)]

end Grid

namespace Scales
variable (S : Scales) (d : MultiValueData a)
local notation "B" => S.c ^ S.r

local notation "C₀" => neutralPaperData d B S.θ

/-- The record and sites can be read on the neutral geometry, before selecting pivots. -/
def profileCounts (Y s : ℕ) (p : (C₀).PaperProtocolValue Y s) :
    (C₀).Source Y → (C₀).PivotRecord Y :=
  if h : (S.grid d Y).Valid then
    (S.grid d Y).pivots (C₀) Y s (records (C₀) Y s p) (MembershipParameters.center d Y) h
  else fun _ _ => ⟨0, Nat.zero_lt_succ _⟩

def profilePivot : PaperSelection d B S.θ := S.profileCounts d

theorem profileCounts_eq {Y : ℕ} (hv : (S.grid d Y).Valid) (s : ℕ)
    (p : (C₀).PaperProtocolValue Y s) :
    S.profileCounts d Y s p =
      (S.grid d Y).pivots (C₀) Y s (records (C₀) Y s p) (MembershipParameters.center d Y) hv := by
  rw [profileCounts, dite_eq_left hv]

local notation "C" => paperData d B S.θ (S.profilePivot d)

theorem profilePivot_eq {Y : ℕ} (hv : (S.grid d Y).Valid) (s : ℕ) (w : (C).Remainder Y s) :
    (C).pivotCounts Y s w =
      (S.grid d Y).pivots (C) Y s (siteRecord d B S.θ (S.profilePivot d) Y s w)
        (MembershipParameters.center d Y) hv := by
  rw [← records_decode]
  exact S.profileCounts_eq d hv s (((C).paperProtocol Y s).decode w)

theorem profile_dominates (h : S.Valid d) :
    S.Dominates d (S.profilePivot d) (S.profileCardModel d) (S.profileReserve d) := by
  filter_upwards [h.eventually_good] with Y hY
  intro s _ w x r
  rw [S.profilePivot_eq d hY.valid s w]
  let W := siteRecord d B S.θ (S.profilePivot d) Y s w
  let v := MembershipParameters.center d Y
  change _ ≤ (S.grid d Y).countRow (C) Y s W v x r
  rw [← sum_coe_sort, Grid.countRow]
  have he : vbar d Y = v 0 := Fin.sum_univ_one _
  unfold profileCardModel
  rw [he]
  exact sum_le_sum fun u _ => (S.grid d Y).modelCount_le_countCell (C) Y s W v x r u

end Scales
end LambertDigits.Resonance.Lattice
