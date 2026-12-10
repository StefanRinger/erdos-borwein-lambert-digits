import LambertDigits.NumberFields.Binary.TwistedIdeals.CellGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! # Exact volumes and disjointness of half-open real lattice cells -/
noncomputable section
open Finset Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {d : ℕ}

/-- Half-open real cells form a genuine disjoint partition. -/
def halfOpenCell (M : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun i => Set.Ico ((M : ℝ) * z i) ((M : ℝ) * (z i + 1)))

/-- The actual cell containing a real point. -/
def realIndex (M : ℕ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i => ⌊x i / (M : ℝ)⌋

@[simp] theorem mem_halfOpenCell (M : ℕ) (hM : 0 < M) (z : Fin d → ℤ) (x : Fin d → ℝ) :
    x ∈ halfOpenCell M z ↔ realIndex M x = z := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [halfOpenCell, Set.mem_univ_pi, Set.mem_Ico, realIndex, funext_iff]
  apply forall_congr'
  intro i
  rw [Int.floor_eq_iff]
  rw [le_div_iff₀ hMr, div_lt_iff₀ hMr]
  simp [mul_comm]

/-- Each real point lies in the actual half-open cell indexed by its floors. -/
theorem mem_halfOpenCell_index (M : ℕ) (hM : 0 < M) (x : Fin d → ℝ) :
    x ∈ halfOpenCell M (realIndex M x) := (mem_halfOpenCell M hM _ _).mpr rfl

/-- Half-open cells are contained in the corresponding closed cubes. -/
theorem halfOpenCell_subset (M : ℕ) (z : Fin d → ℤ) :
    halfOpenCell M z ⊆ realCell M z := by
  intro x hx
  simp only [halfOpenCell, Set.mem_univ_pi, Set.mem_Ico] at hx
  exact ⟨fun i => (hx i).1, fun i => (hx i).2.le⟩

/-- Their measurable boundaries and exact volume are independent of their location. -/
theorem measurableSet_halfOpenCell (M : ℕ) (z : Fin d → ℤ) :
    MeasurableSet (halfOpenCell M z) := MeasurableSet.univ_pi fun _ => measurableSet_Ico

@[simp] theorem volume_halfOpenCell (M : ℕ) (z : Fin d → ℤ) :
    volume (halfOpenCell M z) = ENNReal.ofReal ((M : ℝ) ^ d) := by
  rw [halfOpenCell, Real.volume_pi_Ico]
  have heq (i : Fin d) : (M : ℝ) * (z i + 1) - (M : ℝ) * z i = M := by ring
  simp_rw [heq]
  simp [ENNReal.ofReal_pow, Nat.cast_nonneg]

@[simp] theorem volume_real_halfOpenCell (M : ℕ) (z : Fin d → ℤ) :
    volume.real (halfOpenCell M z) = (M : ℝ) ^ d := by
  rw [measureReal_def, volume_halfOpenCell, ENNReal.toReal_ofReal (by positivity)]

/-- Distinct actual real cells are disjoint, including their half-open endpoints. -/
theorem halfOpenCell_disjoint (M : ℕ) (hM : 0 < M) {z y : Fin d → ℤ} (hzy : z ≠ y) :
    Disjoint (halfOpenCell M z) (halfOpenCell M y) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hzy (((mem_halfOpenCell M hM z x).mp hx).symm.trans
    ((mem_halfOpenCell M hM y x).mp hy))

/-- Literal integer points of a cell belong even to its half-open real version. -/
theorem cast_mem_halfOpenCell (M : ℕ) (z : Fin d → ℤ) {x : Fin d → ℤ}
    (hx : x ∈ latticeCell M z) : (fun i => (x i : ℝ)) ∈ halfOpenCell M z := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  simp only [halfOpenCell, Set.mem_univ_pi, Set.mem_Ico]
  intro i
  dsimp [cellPoint]
  push_cast
  have hr0 : (0 : ℝ) ≤ (r i).val := by positivity
  have hrM : ((r i).val : ℝ) < M := by exact_mod_cast (r i).isLt
  constructor <;> nlinarith

/-- Conversely no integer point is lost by passing to the actual integer cell. -/
theorem cast_mem_halfOpenCell_iff (M : ℕ) (hM : 0 < M) (z x : Fin d → ℤ) :
    (fun i => (x i : ℝ)) ∈ halfOpenCell M z ↔ x ∈ latticeCell M z := by
  refine ⟨fun hx => ?_, cast_mem_halfOpenCell M z⟩
  have hi := cast_mem_halfOpenCell M (cellIndex M x)
    ((mem_latticeCell M hM _ x).mpr rfl)
  exact (mem_latticeCell M hM z x).mpr
    (((mem_halfOpenCell M hM _ _).mp hi).symm.trans ((mem_halfOpenCell M hM _ _).mp hx))

/-- A coordinate-bounded region has a finite literal cell container. -/
theorem exists_cellContainer (M : ℕ) (hM : 0 < M) (D : Set (Fin d → ℝ))
    (A : ℝ) (hA : 0 ≤ A) (hD : ∀ x ∈ D, ∀ i, |x i| ≤ A) :
    ∃ C : Finset (Fin d → ℤ), ∀ x ∈ D, ∃ z ∈ C, x ∈ halfOpenCell M z := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let K : ℤ := (⌈A / (M : ℝ)⌉₊ : ℕ) + 1
  let C := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-K) K)
  refine ⟨C, fun x hx => ⟨realIndex M x, ?_, mem_halfOpenCell_index M hM x⟩⟩
  simp only [C, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have ha := abs_le.mp (hD x hx i)
  have hlo := Int.floor_le (x i / (M : ℝ))
  have hhi := Int.lt_floor_add_one (x i / (M : ℝ))
  have hceil := Nat.le_ceil (A / (M : ℝ))
  have hxd : -(A / (M : ℝ)) ≤ x i / M ∧ x i / M ≤ A / M := by
    constructor
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right ha.1 hMr.le
    · exact div_le_div_of_nonneg_right ha.2 hMr.le
  have hleft : (-K : ℝ) ≤ (realIndex M x i : ℤ) := by
    dsimp [K, realIndex]
    push_cast
    linarith
  have hright : ((realIndex M x i : ℤ) : ℝ) ≤ K := by
    dsimp [K, realIndex]
    push_cast
    linarith
  exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩

end LambertDigits.NumberFields.Binary.TwistedIdeals
