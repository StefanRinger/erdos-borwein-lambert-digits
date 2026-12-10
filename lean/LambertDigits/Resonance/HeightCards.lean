import LambertDigits.Resonance.HeightWeights
import LambertDigits.MultiValue.Model.Exponential.ConcreteSelection
import LambertDigits.MultiValue.Model.Exponential.ActualCellCoverage

/-! # Recording the exact heights and the row pivot counts -/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Grid
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

variable (P : Grid) {a : Fin 1 → ℕ} {d : MultiValueData a} (C : ModelData d)
  (Y s : ℕ) (W : C.Dilation Y → ↥(Ioc 0 (C.J Y)) → PaperRestRecord 1 (C.D Y))
  (center : Fin 1 → ℤ)

local notation "A" => P.Member C Y s W center
local notation "K" => P.Cell (C.D Y) (C.L Y)
local notation "U" => P.strip C Y s W center

def strip (c : K) : Strip (A c) P where
  j := fun u => u.val.val
  V := fun u => (W c.1 u.val).outsideClassCount 0
  residue := P.residue (P.base (C.J Y) (C.D Y) s c.1 c.2)
  b := P.b c.2
  injective := fun _ _ h => Subtype.ext (Subtype.ext h)
  same := fun u => (mem_filter.mp (mem_filter.mp u.property).1).2
  inside := fun u => (P.window_spec _ _ _).mp (mem_filter.mp (P.members_base u.property)).1

structure Regular (μ v : ℝ) : Prop where
  valid : P.Valid
  mean : P.M = P.t * (μ + v)
  lower : 3 * (P.H : ℝ) + P.L₀ ≤ μ / 2
  scale : 6 * (P.H : ℝ) * (P.H + 2 * (P.L₀ : ℝ)) ≤ 7 * μ
  pos : 0 < μ

theorem strip_regular {μ : ℝ} (h : P.Regular μ (center 0)) (c : K) :
    (U c).Regular μ (center 0) := by
  refine ⟨h.valid, h.mean, ?_, h.lower, h.scale, h.pos⟩
  intro u
  change |((W c.1 u.val).outsideClassCount 0 : ℝ) - (center 0 : ℝ)| ≤ P.L₀
  exact_mod_cast (mem_filter.mp u.property).2.2 0

def cards (x : C.Source Y) (c : K) (u : A c) : Height :=
  cardOfCounts 0 ((U c).offset u) (fun l => x (C.site Y s c.1 u.val, l))

def raw :=
  fullCardProtocol (pivot := (0 : Fin 1)) A (P.location C Y s W center) (fun c => (U c).offset)

local notation "T" => P.cards C Y s W center

def countCell (x : C.Source Y) (c : K) : ℕ :=
  realCellPivotCount univ (fun u => (U c).size (T x c u))
    (P.b c.2) P.H P.k P.width P.blocks P.threshold

def countRow (x : C.Source Y) (r : C.Dilation Y) : ℕ :=
  ∑ u : ↥(P.cells (C.L Y)), P.countCell C Y s W center x (r,u)

theorem countRow_le (h : P.Valid) (x : C.Source Y) (r : C.Dilation Y) :
    P.countRow C Y s W center x r ≤ C.J Y := by
  let M := fun u => P.members s r u (W r) center
  have hd : (P.cells (C.L Y) : Set ℤ).PairwiseDisjoint M := by
    intro u _ v _ hne
    exact (P.window_disjoint h.hH (C.J Y) hne).mono
      (fun _ hj => (mem_filter.mp (P.members_base hj)).1)
      (fun _ hj => (mem_filter.mp (P.members_base hj)).1)
  calc
    _ ≤ ∑ u : ↥(P.cells (C.L Y)), (M u).card := by
      apply sum_le_sum
      intro u _
      refine (realCellPivotCount_le_card _ _ _ _ _ _ _ _ h.hk.le P.width_nonneg).trans ?_
      rw [card_univ, Fintype.card_coe]
    _ = ∑ u ∈ P.cells (C.L Y), (M u).card := sum_coe_sort _ (fun u => (M u).card)
    _ = ((P.cells (C.L Y)).biUnion M).card := (card_biUnion hd).symm
    _ ≤ Fintype.card ↥(Ioc 0 (C.J Y)) := card_le_univ _
    _ = C.J Y := by simp

def pivots (h : P.Valid) (x : C.Source Y) : C.PivotRecord Y :=
  fun r => ⟨_, Nat.lt_succ_of_le (P.countRow_le C Y s W center h x r)⟩

variable (h : P.Valid)

theorem pivots_eq {x y : C.Source Y}
    (he : P.raw C Y s W center x = P.raw C Y s W center y) :
    P.pivots C Y s W center h x = P.pivots C Y s W center h y := by
  have hm : (fun c => valueMultiset (T x c)) = (fun c => valueMultiset (T y c)) :=
    congrArg Prod.fst he
  funext r
  apply Fin.ext
  change P.countRow C Y s W center x r = P.countRow C Y s W center y r
  apply sum_congr rfl
  intro u _
  simpa only [filter_true, countCell] using realCellPivotCount_eq_of_valueMultiset_eq
    (T x (r,u)) (T y (r,u)) (congrFun hm (r,u)) (fun _ => True)
    (U (r,u)).size (P.b u) P.H P.k P.width P.blocks P.threshold

def selection (x : C.Source Y) : RealCellSelection A where
  base := fun c => (P.H : ℤ) * (c.2 : ℤ)
  size := fun c u => (U c).size (T x c u)
  label := fun c => (U c).j
  members := fun _ => univ
  H := P.H
  k := P.k
  L0 := P.width
  blocks := P.blocks
  k_pos := h.hk
  L0_nonneg := P.width_nonneg
  blocks_fit := P.blocks_le h
  threshold := fun _ => P.threshold

local notation "S" => P.selection C Y s W center h

theorem selection_length (x : C.Source Y) :
    (S x).ordered.length = ∑ r : C.Dilation Y, (P.pivots C Y s W center h x r : ℕ) := by
  rw [RealCellSelection.ordered_length_pivots]
  calc
    _ = ∑ c : K, P.countCell C Y s W center x c := by
      apply sum_congr rfl
      intro c _
      simp only [selection, countCell, b, gridCellLower, Int.cast_mul, Int.cast_natCast]
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem base_eq (x : C.Source Y) (c : K) : ((S x).base c : ℝ) = P.b c.2 := by
  simp only [selection, b, gridCellLower, Int.cast_mul, Int.cast_natCast]

theorem selection_bounds (x : C.Source Y) (i : Fin (S x).ordered.length) :
    -(P.r : ℝ) * (C.L Y) + 2 * P.guard ≤ (S x).sizeOf ((S x).ordered.get i) ∧
    (S x).sizeOf ((S x).ordered.get i) ≤ -P.guard := by
  let v := (S x).ordered.get i
  have hv := (S x).selected_size_bounds (((S x).mem_ordered v).mp ((S x).ordered.get_mem i))
  rw [P.base_eq C Y s W center h] at hv
  have hc := P.cell_bounds h v.1.2.property
  change P.b ↑v.1.2 ≤ (S x).sizeOf v ∧ (S x).sizeOf v + P.k < P.b ↑v.1.2 + P.H at hv
  refine ⟨hc.1.trans hv.1, ?_⟩
  change (S x).sizeOf v ≤ _
  linarith [h.hk, hc.2, Nat.cast_nonneg (α := ℝ) P.H]

theorem in_band (x : C.Source Y) (c : K) (u : A c) (hu : inBand (S x) c u) :
    (U c).Central (T x c u) := by
  unfold inBand at hu
  rw [P.base_eq C Y s W center h] at hu
  exact hu

end LambertDigits.Resonance.Lattice.Grid
