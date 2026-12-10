import LambertDigits.NumberFields.Binary.TwistedIdeals.PartialCells
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Basic

/-! # Actual partial lattice cells meet the geometric boundary -/

noncomputable section
open Finset Set
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {d : ℕ}

/-- The closed real cube containing the actual integer cell. -/
def realCell (M : ℕ) (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.Icc (fun i => (M : ℝ) * z i) (fun i => (M : ℝ) * (z i + 1))

/-- Every actual lattice point belongs to its closed real cell. -/
theorem cast_mem_realCell (M : ℕ) (z : Fin d → ℤ) {x : Fin d → ℤ}
    (hx : x ∈ latticeCell M z) : (fun i => (x i : ℝ)) ∈ realCell M z := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · intro i
    dsimp [cellPoint]
    push_cast
    have hr : (0 : ℝ) ≤ (r i).val := by positivity
    linarith
  · intro i
    dsimp [cellPoint]
    push_cast
    have hr : ((r i).val : ℝ) < M := by exact_mod_cast (r i).isLt
    nlinarith

/-- A connected set which meets a set and its complement meets its frontier. -/
theorem exists_mem_frontier_of_preconnected {E : Type*} [TopologicalSpace E]
    {C D : Set E} (hC : IsPreconnected C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) (hxD : x ∈ D) (hyD : y ∉ D) :
    ∃ z ∈ C, z ∈ frontier D := by
  by_contra hn
  push_neg at hn
  have hsub : C ⊆ interior D ∪ interior Dᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact hn
  have hd : Disjoint (interior D) (interior Dᶜ) := by
    apply Set.disjoint_left.mpr
    intro z hz hzc
    exact (interior_subset hzc) (interior_subset hz)
  rcases hC.subset_or_subset isOpen_interior isOpen_interior hd hsub with h | h
  · exact hyD (interior_subset (h hy))
  · exact (interior_subset (h hx)) hxD

/-- Every partially occupied actual cell meets the frontier of the actual region. -/
theorem partialCell_meets_frontier (M : ℕ) (hM : 0 < M)
    (S : Finset (Fin d → ℤ)) (D : Set (Fin d → ℝ))
    (hS : ∀ x : Fin d → ℤ, x ∈ S ↔ (fun i => (x i : ℝ)) ∈ D)
    {z : Fin d → ℤ} (hz : z ∈ partialCells M S) :
    ∃ y ∈ realCell M z, y ∈ frontier D := by
  obtain ⟨hz, hfull⟩ := Finset.mem_filter.mp hz
  obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, hyS⟩ := Finset.not_subset.mp hfull
  have hxcell : x ∈ latticeCell M z := (mem_latticeCell M hM z x).mpr hxz
  exact exists_mem_frontier_of_preconnected (convex_Icc _ _).isPreconnected
    (cast_mem_realCell M z hxcell) (cast_mem_realCell M z hy)
    ((hS x).mp hx) (fun h => hyS ((hS y).mpr h))

/-- A finite collection of nearby cell indices around a real centre. -/
def nearbyCells (M : ℕ) (k : ℕ) (c : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc
    (⌊c i / (M : ℝ)⌋ - (k + 1 : ℤ)) (⌊c i / (M : ℝ)⌋ + (k + 1 : ℤ)))

@[simp] theorem nearbyCells_card (M k : ℕ) (c : Fin d → ℝ) :
    (nearbyCells M k c).card = (2 * k + 3) ^ d := by
  simp only [nearbyCells, Fintype.card_piFinset, Int.card_Icc]
  have heq (i : Fin d) :
      (⌊c i / (M : ℝ)⌋ + (k + 1 : ℤ) + 1 -
        (⌊c i / (M : ℝ)⌋ - (k + 1 : ℤ))).toNat = 2 * k + 3 := by omega
  simp_rw [heq]
  simp

/-- A cube containing a point within `k M` in every coordinate has a nearby index. -/
theorem mem_nearbyCells_of_close (M : ℕ) (hM : 0 < M) (k : ℕ)
    (c x : Fin d → ℝ) (z : Fin d → ℤ)
    (hx : x ∈ realCell M z) (hclose : ∀ i, |x i - c i| ≤ (k : ℝ) * M) :
    z ∈ nearbyCells M k c := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [nearbyCells, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hlo := hx.1 i
  have hhi := hx.2 i
  have hnear := abs_le.mp (hclose i)
  have hflo := Int.floor_le (c i / (M : ℝ))
  have hfhi := Int.lt_floor_add_one (c i / (M : ℝ))
  have hfl : (⌊c i / (M : ℝ)⌋ : ℝ) * M ≤ c i := (le_div_iff₀ hMr).mp hflo
  have hfh : c i < ((⌊c i / (M : ℝ)⌋ : ℝ) + 1) * M :=
    (div_lt_iff₀ hMr).mp hfhi
  have hzlo : ((⌊c i / (M : ℝ)⌋ - (k + 1 : ℤ) : ℤ) : ℝ) ≤ z i := by
    push_cast
    nlinarith
  have hzhi : (z i : ℝ) ≤ (⌊c i / (M : ℝ)⌋ + (k + 1 : ℤ) : ℤ) := by
    push_cast
    nlinarith
  exact ⟨by exact_mod_cast hzlo, by exact_mod_cast hzhi⟩

end LambertDigits.NumberFields.Binary.TwistedIdeals
