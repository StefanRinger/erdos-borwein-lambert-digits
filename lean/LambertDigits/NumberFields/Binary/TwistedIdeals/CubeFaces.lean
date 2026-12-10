import LambertDigits.NumberFields.Binary.TwistedIdeals.LipschitzCover
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Genuine finite boundary charts from a smooth compact cube parametrization -/
noncomputable section
open Set
open scoped Classical NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {k J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual face of the unit cube obtained by fixing one coordinate. -/
def cubeFace (i : Fin (k + 1)) (b : Bool) (x : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  i.insertNth (if b then 1 else 0) x

/-- Every inserted face remains in the full unit cube. -/
theorem cubeFace_mem (i : Fin (k + 1)) (b : Bool) {x : Fin k → ℝ}
    (hx : x ∈ unitBox k) : cubeFace i b x ∈ unitBox (k + 1) := by
  constructor
  · intro j
    induction j using i.succAboveCases with
    | x => cases b <;> simp [cubeFace]
    | p j => simpa [cubeFace] using hx.1 j
  · intro j
    induction j using i.succAboveCases with
    | x => cases b <;> simp [cubeFace]
    | p j => simpa [cubeFace] using hx.2 j

/-- The face maps are globally smooth affine maps. -/
theorem contDiff_cubeFace (i : Fin (k + 1)) (b : Bool) :
    ContDiff ℝ 1 (cubeFace i b) := by
  apply contDiff_pi.mpr
  intro j
  induction j using i.succAboveCases with
  | x => simpa [cubeFace] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin k → ℝ => (if b then 1 else 0 : ℝ))
  | p j => simpa [cubeFace] using (contDiff_apply ℝ ℝ j : ContDiff ℝ 1 fun x : Fin k → ℝ => x j)

/-- A cube parameter with a noninterior coordinate lies on a literal face. -/
theorem exists_cubeFace {x : Fin (k + 1) → ℝ} (hx : x ∈ unitBox (k + 1))
    (hstrict : ¬ ∀ i, 0 < x i ∧ x i < 1) :
    ∃ i b y, y ∈ unitBox k ∧ cubeFace i b y = x := by
  push_neg at hstrict
  obtain ⟨i, hi⟩ := hstrict
  have hy : i.removeNth x ∈ unitBox k := ⟨fun j => hx.1 _, fun j => hx.2 _⟩
  by_cases h0 : x i = 0
  · refine ⟨i, false, i.removeNth x, hy, ?_⟩
    exact Fin.insertNth_eq_iff.mpr ⟨by simpa using h0.symm, rfl⟩
  · have h1 : x i = 1 := by
      have hp : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm h0)
      exact le_antisymm (hx.2 i) (hi hp)
    refine ⟨i, true, i.removeNth x, hy, ?_⟩
    exact Fin.insertNth_eq_iff.mpr ⟨by simpa using h1.symm, rfl⟩

/-- All cube faces of a finite smooth family have one common Lipschitz bound. -/
theorem cubeFaces_uniform_lipschitz
    (f : Fin J → (Fin (k + 1) → ℝ) → E) (hf : ∀ j, ContDiff ℝ 1 (f j)) :
    ∃ L : ℝ≥0, ∀ j i b, LipschitzOnWith L (fun x => f j (cubeFace i b x)) (unitBox k) := by
  have hex : ∀ t : Fin J × Fin (k + 1) × Bool,
      ∃ L : ℝ≥0, LipschitzOnWith L (fun x => f t.1 (cubeFace t.2.1 t.2.2 x)) (unitBox k) := by
    intro t
    exact ((hf t.1).comp (contDiff_cubeFace t.2.1 t.2.2)).contDiffOn.exists_lipschitzOnWith
      (by norm_num) (convex_Icc 0 1) isCompact_Icc
  choose L hL using hex
  refine ⟨Finset.univ.sup L, fun j i b => ?_⟩
  exact (hL (j, i, b)).weaken (Finset.le_sup (f := L) (Finset.mem_univ _))

/-- A compact cube parametrization whose strict parameters land in the interior
produces genuine finite Lipschitz boundary charts of codimension one. -/
theorem exists_lipschitz_boundary_charts_of_cube
    (D : Set E) (f : Fin J → (Fin (k + 1) → ℝ) → E)
    (hf : ∀ j, ContDiff ℝ 1 (f j))
    (hcover : ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox (k + 1) ∧ f j x = y)
    (hinterior : ∀ j x, (∀ i, 0 < x i ∧ x i < 1) → f j x ∈ interior D) :
    ∃ N : ℕ, ∃ L : ℝ≥0, ∃ g : Fin N → (Fin k → ℝ) → E,
      (∀ j, LipschitzOnWith L (g j) (unitBox k)) ∧
      ∀ y ∈ frontier D, ∃ j x, x ∈ unitBox k ∧ g j x = y := by
  obtain ⟨L, hL⟩ := cubeFaces_uniform_lipschitz f hf
  let e := (Fintype.equivFin (Fin J × Fin (k + 1) × Bool)).symm
  refine ⟨_, L, fun j x => f (e j).1 (cubeFace (e j).2.1 (e j).2.2 x), ?_, ?_⟩
  · intro j; exact hL _ _ _
  · intro y hy
    obtain ⟨j, x, hx, hxy⟩ := hcover y hy
    have hn : ¬ ∀ i, 0 < x i ∧ x i < 1 := by
      intro hs
      exact hy.2 (hxy ▸ hinterior j x hs)
    obtain ⟨i, b, z, hz, hzx⟩ := exists_cubeFace hx hn
    refine ⟨e.symm (j, i, b), z, hz, ?_⟩
    simpa [hzx] using hxy

end LambertDigits.NumberFields.Binary.TwistedIdeals
