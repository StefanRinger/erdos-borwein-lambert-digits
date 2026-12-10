import LambertDigits.Resonance.ProfileRecords
import LambertDigits.Resonance.CoverageBands
import LambertDigits.Resonance.Geometry.Converse.CellWindow
import LambertDigits.MultiValue.Model.Exponential.RealSelection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughSupply

/-! # Full lattice cells and their arithmetic bases -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Geometric data at one scale. The guard bounds the margins at both ends of a row. -/
structure Grid where
  r : ℕ
  t : ℕ
  H : ℕ
  L₀ : ℕ
  M : ℝ
  k : ℝ
  guard : ℝ
  threshold : ℝ

namespace Grid
variable (P : Grid)

def width : ℝ := (4 * (P.t : ℝ) + 1) * P.L₀

def step : ℝ := P.k + P.width

def blocks : ℕ := ⌊P.H / P.step⌋₊

def b (u : ℤ) : ℝ := gridCellLower P.H u

def cells (L : ℕ) : Finset ℤ :=
  (paperCellNumbers P.r (2 * P.guard) L P.H).image
    (fun u => u - ⌈P.guard / P.H⌉)

def window (J : ℕ) (u : ℤ) : Finset ↥(Ioc 0 J) :=
  univ.filter fun j => InPaperCell P.r P.M (P.b u) P.H 0 (j : ℕ)

def base (J D s d : ℕ) (u : ℤ) : Finset ↥(Ioc 0 J) :=
  (P.window J u).filter fun j => RoughAt D (ceilIndex d s + (j : ℕ))

/-- Endpoint conditions for a complete grid. -/
structure Valid : Prop where
  hr : 0 < P.r
  ht : 0 < P.t
  hH : 0 < P.H
  hM : 0 ≤ P.M
  hk : 0 < P.k
  hτ : 0 < P.threshold
  hMG : P.M ≤ P.guard
  hHG : 2 * (P.H : ℝ) ≤ P.guard

theorem cells_card (L : ℕ) :
    (P.cells L).card = (paperCellNumbers P.r (2 * P.guard) L P.H).card := by
  exact Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

theorem cell_bounds (h : P.Valid) {L : ℕ} {u : ℤ} (hu : u ∈ P.cells L) :
    -(P.r : ℝ) * L + 2 * P.guard ≤ P.b u ∧
      P.b u + P.H ≤ -4 * (P.H : ℝ) - P.guard := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  obtain ⟨ha, hb⟩ := (mem_paperCellNumbers_iff h.hH v).mp hv
  have hH : (0 : ℝ) < P.H := by exact_mod_cast h.hH
  have hc := (div_le_iff₀ hH).mp (Int.le_ceil (P.guard / P.H))
  have hd := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (P.guard / P.H)) hH
  rw [add_mul, div_mul_cancel₀ _ hH.ne'] at hd
  simp only [b, gridCellLower, Int.cast_sub] at *
  constructor <;> linarith [h.hHG]

theorem window_disjoint (hH : 0 < P.H) (J : ℕ) {u v : ℤ} (huv : u ≠ v) :
    Disjoint (P.window J u) (P.window J v) := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  exact huv (gridCell_unique hH (mem_filter.mp hj).2 (mem_filter.mp hj').2)

theorem window_spec (J : ℕ) (u : ℤ) (j : ↥(Ioc 0 J)) :
    j ∈ P.window J u ↔
      P.b u ≤ P.M - ((j : ℕ) : ℝ) * P.r ∧
      P.M - ((j : ℕ) : ℝ) * P.r < P.b u + P.H := by
  simp only [window, mem_filter, mem_univ, true_and, InPaperCell, Int.cast_zero,
    add_zero, Int.cast_natCast]

theorem width_nonneg : 0 ≤ P.width := by unfold width; positivity

theorem step_pos (h : P.Valid) : 0 < P.step := add_pos_of_pos_of_nonneg h.hk P.width_nonneg

theorem blocks_le (h : P.Valid) : (P.blocks : ℝ) * P.step ≤ P.H :=
  (le_div_iff₀ (P.step_pos h)).mp (Nat.floor_le (div_nonneg
    (Nat.cast_nonneg _) (P.step_pos h).le))

theorem block_le (h : P.Valid) {i : ℕ} (hi : i ∈ range P.blocks) :
    ((i + 1 : ℕ) : ℝ) * P.step ≤ P.H := by
  apply le_trans _ (P.blocks_le h)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi)) (P.step_pos h).le

theorem trimmed_bottom {u : ℤ} {i : ℕ} {m n : ℤ}
    (hm : some m ∈ modelBottom (P.b u) P.k P.t P.L₀ i)
    (hd : |(n : ℝ) - m| ≤ 2 * (P.t : ℝ) * P.L₀) :
    (n : ℝ) ∈ realBottom (P.b u) P.k P.width i := by
  obtain ⟨m', heq, hlo, hhi⟩ := hm
  cases heq
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  unfold realBottom width
  constructor <;> linarith

theorem bottoms_disjoint (h : P.Valid) (u : ℤ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (modelBottom (P.b u) P.k P.t P.L₀ i) (modelBottom (P.b u) P.k P.t P.L₀ j) := by
  apply Set.disjoint_left.mpr
  rintro x hx hy
  obtain ⟨m, rfl, hm⟩ := hx
  have hd : |(m : ℝ) - m| ≤ 2 * (P.t : ℝ) * P.L₀ := by
    rw [sub_self, abs_zero]
    positivity
  exact Set.disjoint_left.mp (realBottom_disjoint h.hk.le P.width_nonneg hij)
    (P.trimmed_bottom (u := u) (i := i) ⟨m, rfl, hm⟩ hd) (P.trimmed_bottom hy hd)


abbrev Cell (D L : ℕ) := ↥(Ioc (D / 2) D) × ↥(P.cells L)

def residueSet {J : ℕ} (S : Finset ↥(Ioc 0 J)) (a : ℕ) : Finset ↥(Ioc 0 J) :=
  S.filter fun j => (j : ℕ) % P.t = a

theorem max_residue {J : ℕ} (S : Finset ↥(Ioc 0 J)) (ht : 0 < P.t) :
    ∃ a : ℕ, a < P.t ∧ ∀ b < P.t, (P.residueSet S b).card ≤ (P.residueSet S a).card := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range P.t)
    (fun b => (P.residueSet S b).card) (nonempty_range_iff.mpr ht.ne')
  exact ⟨a, mem_range.mp ha, fun b hb => hmax b (mem_range.mpr hb)⟩

/-- Deterministic choice of the least maximizer. -/
def residue {J : ℕ} (S : Finset ↥(Ioc 0 J)) : ℕ :=
  if ht : 0 < P.t then Nat.find (P.max_residue S ht) else 0

def sites (J D s d : ℕ) (u : ℤ) : Finset ↥(Ioc 0 J) :=
  P.residueSet (P.base J D s d u) (P.residue (P.base J D s d u))

theorem sites_subset (J D s d : ℕ) (u : ℤ) : P.sites J D s d u ⊆ P.base J D s d u :=
  filter_subset _ _

theorem sites_card (ht : 0 < P.t) (J D s d : ℕ) (u : ℤ) :
    (P.base J D s d u).card ≤ P.t * (P.sites J D s d u).card := by
  let S := P.base J D s d u
  have hmax := (Nat.find_spec (P.max_residue S ht)).2
  unfold sites residue
  rw [dite_eq_left ht]
  calc
    S.card = ∑ a ∈ range P.t, (P.residueSet S a).card :=
      card_eq_sum_card_fiberwise (f := fun j : ↥(Ioc 0 J) => (j : ℕ) % P.t)
        (fun j _ => mem_range.mpr (Nat.mod_lt _ ht))
    _ ≤ ∑ _a ∈ range P.t, (P.residueSet S (Nat.find (P.max_residue S ht))).card :=
      sum_le_sum (fun a ha => hmax a (mem_range.mp ha))
    _ = _ := by simp [S]

def members {J D rank : ℕ} (s d : ℕ) (u : ℤ) (W : ↥(Ioc 0 J) → PaperRestRecord rank D)
    (center : Fin rank → ℤ) : Finset ↥(Ioc 0 J) :=
  (P.sites J D s d u).filter fun j => Clean (W j) d ∧
    ∀ i, |((W j).outsideClassCount i : ℤ) - center i| ≤ (P.L₀ : ℤ)

theorem members_base {J D rank s d : ℕ} {u : ℤ} {W : ↥(Ioc 0 J) → PaperRestRecord rank D}
    {center : Fin rank → ℤ} :
    P.members s d u W center ⊆ P.base J D s d u :=
  (filter_subset _ _).trans (P.sites_subset J D s d u)

end Grid
end LambertDigits.Resonance.Lattice
