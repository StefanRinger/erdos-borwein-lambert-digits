import LambertDigits.Resonance.ColourCards
import LambertDigits.Resonance.ColourModel
import LambertDigits.Resonance.CoverageRecords
import LambertDigits.Resonance.CoverageSelection
import LambertDigits.Resonance.CoverageMask
import LambertDigits.Resonance.CoverageProbabilities
import LambertDigits.MultiValue.Model.Exponential.PaperSelection

/-! # Model hits retained by the tagged exchange -/

noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open Colour

variable {a : Fin 2 → ℕ}

namespace Grid
variable (P : Grid) {d : MultiValueData a} (C : ModelData d)
  (Y s : ℕ) (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 2 (C.D Y))
  (center : Fin 2 → ℤ) (x : C.Source Y) (r : C.Dilation Y)

local notation "μ" => C.mean Y 0 + C.mean Y 1
local notation "m₁" => C.mean Y 1

def taggedSize (u : ℤ) (j : ↥(Ioc 0 (C.J Y))) : ℝ :=
  if |((C.rowSource Y s r x) (j,1) : ℝ) - m₁| ≤ 2 * Real.sqrt (μ) then
    ((C.rowSource Y s r x) (j,0) : ℝ) + (C.rowSource Y s r x) (j,1) +
      (W r j).outsideClassCount 0 + (W r j).outsideClassCount 1 - (j : ℕ) * (P.r : ℝ)
  else P.b u + P.H

theorem colourCountCell_eq (u : ↥(P.cells (C.L Y))) :
    P.colourCountCell C Y s W center x (r,u) =
      realCellPivotCount (P.members s r u (W r) center) (P.taggedSize C Y s W x r u)
        (P.b u) P.H P.k P.width P.blocks P.threshold := by
  have he := realCellPivotCount_typical_subtype (P.members s r u (W r) center)
    (P.taggedSize C Y s W x r u) (fun _ => True) id
    (P.b u) P.H P.k P.width P.blocks P.threshold
  simp only [filter_true,id_eq] at he
  rw [← he, colourCountCell]
  congr 1
  funext j
  unfold Band.size colourCards taggedSize
  rw [Band.actual_size]
  rfl

theorem tagged_dominates (ht : P.t = 1) (u : ↥(P.cells (C.L Y))) :
    P.modelCount u (P.members s r u (W r) center)
      (fun j => tagged (μ) (m₁) P.r j (center 0 + center 1))
      (fun v => modelReserve (P.b v) P.H P.t P.L₀) (C.rowSource Y s r x) ≤
    P.colourCountCell C Y s W center x (r,u) := by
  rw [P.colourCountCell_eq C Y s W center x r u]
  apply P.modelCount_le_realCellPivotCount
  intro j hj n hn
  unfold tagged at hn
  split at hn
  · rename_i hc
    obtain rfl := Option.some.inj hn
    have hdev (b : Fin 2) :
        |((W r j).outsideClassCount b : ℝ) - (center b : ℝ)| ≤ (P.L₀ : ℝ) := by
      exact_mod_cast (mem_filter.mp hj).2.2 b
    rw [taggedSize, ite_eq_left hc, ht]
    unfold cardSize
    push_cast
    rw [abs_le]
    have h0 := abs_le.mp (hdev 0)
    have h1 := abs_le.mp (hdev 1)
    constructor <;> linarith
  · contradiction

end Grid

namespace Scales
variable (S : Scales) (d : MultiValueData a)
local notation "B" => S.c ^ S.r

local notation "C₀" => neutralPaperData d B S.θ

/-- The record and sites can be read on the neutral geometry, before selecting colourPivots. -/
def colourCounts (Y s : ℕ) (p : (C₀).PaperProtocolValue Y s) :
    (C₀).Source Y → (C₀).PivotRecord Y :=
  if h : (S.grid d Y).Valid then
    (S.grid d Y).colourPivots (C₀) Y s (records (C₀) Y s p) (MembershipParameters.center d Y) h
  else fun _ _ => ⟨0, Nat.zero_lt_succ _⟩

def colourPivot : PaperSelection d B S.θ := S.colourCounts d

theorem colourCounts_eq {Y : ℕ} (hv : (S.grid d Y).Valid) (s : ℕ)
    (p : (C₀).PaperProtocolValue Y s) :
    S.colourCounts d Y s p =
      (S.grid d Y).colourPivots (C₀) Y s (records (C₀) Y s p) (MembershipParameters.center d Y) hv := by
  rw [colourCounts, dite_eq_left hv]

local notation "C" => paperData d B S.θ (S.colourPivot d)

theorem colourPivot_eq {Y : ℕ} (hv : (S.grid d Y).Valid) (s : ℕ) (w : (C).Remainder Y s) :
    (C).pivotCounts Y s w =
      (S.grid d Y).colourPivots (C) Y s (siteRecord d B S.θ (S.colourPivot d) Y s w)
        (MembershipParameters.center d Y) hv := by
  rw [← records_decode]
  exact S.colourCounts_eq d hv s (((C).paperProtocol Y s).decode w)

theorem colour_dominates (h : S.Valid d) (ht : S.t = 1) :
    S.Dominates d (S.colourPivot d) (S.colourModel d) (S.colourReserve d) := by
  filter_upwards [h.eventually_good] with Y hY
  intro s _ w x r
  rw [S.colourPivot_eq d hY.valid s w]
  let W := siteRecord d B S.θ (S.colourPivot d) Y s w
  let v := MembershipParameters.center d Y
  change _ ≤ (S.grid d Y).colourCountRow (C) Y s W v x r
  rw [← sum_coe_sort, Grid.colourCountRow]
  have he : vbar d Y = v 0 + v 1 := Fin.sum_univ_two _
  have hmass : (C).mean Y 0 + (C).mean Y 1 = mu d.majorantModel Y := by
    have e := d.sum_classWindowMass Y
    rw [Fin.sum_univ_two] at e
    rw [(C).mean_eq_classWindowMass (paperData_parameters d B S.θ (S.colourPivot d)) Y 0,
      (C).mean_eq_classWindowMass (paperData_parameters d B S.θ (S.colourPivot d)) Y 1]
    exact e
  unfold colourModel
  rw [he, ← hmass, ← (C).mean_eq_classWindowMass
    (paperData_parameters d B S.θ (S.colourPivot d)) Y 1]
  exact sum_le_sum fun u _ => (S.grid d Y).tagged_dominates (C) Y s W v x r ht u

end Scales
end LambertDigits.Resonance.Lattice
