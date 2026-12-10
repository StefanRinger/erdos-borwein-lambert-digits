import LambertDigits.Resonance.Geometry.Converse.ChartsWeights

/-!
# Literal cell windows and their complete integer indexing

The cell starts are b=H*k. Full cells lie exactly in the printed height
band. Every j-window is the integer interval calculated from its actual
inequality; its Fin index is j-j₀.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset
open scoped Classical

def paperCellNumbers (angle μ : ℝ) (L H : ℕ) : Finset ℤ :=
  Icc ⌈(-angle * (L : ℝ) + 2 * μ) / (H : ℝ)⌉ (-5)

def gridCellLower (H : ℕ) (k : ℤ) : ℝ := (H : ℝ) * k

theorem mem_paperCellNumbers_iff {angle μ : ℝ} {L H : ℕ} (hH : 0 < H) (k : ℤ) :
    k ∈ paperCellNumbers angle μ L H ↔
      -angle * (L : ℝ) + 2 * μ ≤ gridCellLower H k ∧
        gridCellLower H k + (H : ℝ) ≤ -4 * (H : ℝ) := by
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  simp only [paperCellNumbers, mem_Icc, Int.ceil_le, gridCellLower]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hl := (div_le_iff₀ hH').mp hlo
    have hh : (k : ℝ) ≤ -5 := by exact_mod_cast hhi
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨(div_le_iff₀ hH').mpr (by nlinarith), ?_⟩
    have hh : (k : ℝ) ≤ -5 := by nlinarith
    exact_mod_cast hh

def cellWindowLowerIndex (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) : ℤ :=
  ⌊(μ + (vbar : ℝ) - gridCellLower H k - (H : ℝ)) / angle⌋

def cellWindowUpperIndex (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) : ℤ :=
  ⌊(μ + (vbar : ℝ) - gridCellLower H k) / angle⌋

def integerCellWindow (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) : Finset ℤ :=
  Ioc (cellWindowLowerIndex angle μ vbar H k) (cellWindowUpperIndex angle μ vbar H k)

theorem mem_integerCellWindow_iff {angle : ℝ} (hangle : 0 < angle)
    (μ : ℝ) (vbar : ℤ) (H : ℕ) (k j : ℤ) :
    j ∈ integerCellWindow angle μ vbar H k ↔
      InPaperCell angle μ (gridCellLower H k) H vbar j := by
  simp only [integerCellWindow, mem_Ioc, cellWindowLowerIndex, cellWindowUpperIndex,
    Int.floor_lt, Int.le_floor, InPaperCell]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hl := (div_lt_iff₀ hangle).mp hlo
    have hh := (le_div_iff₀ hangle).mp hhi
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    exact ⟨(div_lt_iff₀ hangle).mpr (by nlinarith),
      (le_div_iff₀ hangle).mpr (by nlinarith)⟩

theorem gridCell_iff_floor {angle μ : ℝ} {vbar j : ℤ} {H : ℕ}
    (hH : 0 < H) (k : ℤ) :
    InPaperCell angle μ (gridCellLower H k) H vbar j ↔
      ⌊(μ + (vbar : ℝ) - (j : ℝ) * angle) / (H : ℝ)⌋ = k := by
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  rw [Int.floor_eq_iff]
  unfold InPaperCell gridCellLower
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨(le_div_iff₀ hH').mpr (by nlinarith),
      (div_lt_iff₀ hH').mpr (by nlinarith)⟩
  · rintro ⟨hlo, hhi⟩
    have hl := (le_div_iff₀ hH').mp hlo
    have hh := (div_lt_iff₀ hH').mp hhi
    constructor <;> nlinarith

theorem gridCell_unique {angle μ : ℝ} {vbar j k k' : ℤ} {H : ℕ}
    (hH : 0 < H)
    (hk : InPaperCell angle μ (gridCellLower H k) H vbar j)
    (hk' : InPaperCell angle μ (gridCellLower H k') H vbar j) : k = k' :=
  ((gridCell_iff_floor hH k).mp hk).symm.trans ((gridCell_iff_floor hH k').mp hk')

theorem integerCellWindow_disjoint {angle μ : ℝ} (hangle : 0 < angle)
    (vbar : ℤ) {H : ℕ} (hH : 0 < H) {k k' : ℤ} (hne : k ≠ k') :
    Disjoint (integerCellWindow angle μ vbar H k) (integerCellWindow angle μ vbar H k') := by
  apply disjoint_left.mpr
  intro j hj hj'
  exact hne (gridCell_unique hH
    ((mem_integerCellWindow_iff hangle μ vbar H k j).mp hj)
    ((mem_integerCellWindow_iff hangle μ vbar H k' j).mp hj'))

/-- Full cells really use positive j at most L under the printed
geometric size assumptions; no read term is silently truncated. -/
theorem cellWindow_index_bounds {angle μ : ℝ} {vbar k j : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv₀ : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hk : k ∈ paperCellNumbers angle μ L H)
    (hj : InPaperCell angle μ (gridCellLower H k) H vbar j) :
    1 ≤ j ∧ j ≤ (L : ℤ) := by
  obtain ⟨hblo, hbhi⟩ := (mem_paperCellNumbers_iff hH k).mp hk
  obtain ⟨hjlo, hjhi⟩ := hj
  have hv₀' : (0 : ℝ) ≤ vbar := by exact_mod_cast hv₀
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hjpos : (0 : ℝ) < j := by nlinarith
  have hjL : (j : ℝ) < (L : ℝ) := by nlinarith
  have hjpos' : (0 : ℤ) < j := by exact_mod_cast hjpos
  have hjL' : j < (L : ℤ) := by exact_mod_cast hjL
  omega

def cellWindowStart (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) : ℤ :=
  cellWindowLowerIndex angle μ vbar H k + 1

def cellWindowLength (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) : ℕ :=
  (cellWindowUpperIndex angle μ vbar H k - cellWindowLowerIndex angle μ vbar H k).toNat

def cellWindowIndex (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ)
    (j : ↥(integerCellWindow angle μ vbar H k)) : Fin (cellWindowLength angle μ vbar H k) :=
  ⟨(j.val - cellWindowStart angle μ vbar H k).toNat, by
    have h := mem_Ioc.mp j.property
    unfold cellWindowStart cellWindowLength
    omega⟩

theorem cellWindowIndex_spec (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ)
    (j : ↥(integerCellWindow angle μ vbar H k)) :
    j.val = cellWindowStart angle μ vbar H k + (cellWindowIndex angle μ vbar H k j : ℕ) := by
  have h := mem_Ioc.mp j.property
  unfold cellWindowIndex cellWindowStart
  dsimp only
  omega

theorem cellWindowIndex_injective (angle μ : ℝ) (vbar : ℤ) (H : ℕ) (k : ℤ) :
    Function.Injective (cellWindowIndex angle μ vbar H k) := by
  intro i j hij
  apply Subtype.ext
  rw [cellWindowIndex_spec angle μ vbar H k i, cellWindowIndex_spec angle μ vbar H k j, hij]

#print axioms mem_paperCellNumbers_iff
#print axioms mem_integerCellWindow_iff
#print axioms gridCell_unique
#print axioms integerCellWindow_disjoint
#print axioms cellWindow_index_bounds
#print axioms cellWindowIndex_spec

end
end LambertDigits.Resonance.Geometry.Converse
