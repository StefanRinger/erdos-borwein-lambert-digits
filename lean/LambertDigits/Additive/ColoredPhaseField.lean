import LambertDigits.Additive.ColoredPhaseLanding

/-! # The genuine weighted reading field on the actual phase cells

The cell code has exactly the same finite target type in every initial
class. The field uses the original uniform class measure and the actual
joint colour budget, including its dependent arithmetic remainder.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact common number of actual target cells in one height phase. -/
def phaseCellCount (ds : Finset ℕ) (x₀ ell g : ℕ) : ℕ :=
  ds.card * ((ell - x₀) / g)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A lossless code of the literal phase cells into their common finite type. -/
def phaseCellCode (ds : Finset ℕ) (x₀ ell : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g) :
    {dx // dx ∈ phaseCells ds x₀ ell a g b} ≃ Fin (phaseCellCount ds x₀ ell g) :=
  (phaseCells ds x₀ ell a g b).equivFinOfCardEq
    (phaseCellsCard ds x₀ ell a hg hx hphase b)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Encode a sublist of the actual phase cells without changing any incidence. -/
def encodePhaseCells (ds : Finset ℕ) (x₀ ell : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (A : Finset (ℕ × ℕ)) : Finset (Fin (phaseCellCount ds x₀ ell g)) :=
  (A.subtype fun dx => dx ∈ phaseCells ds x₀ ell a g b).map
    (phaseCellCode ds x₀ ell hg hx hphase a b).toEmbedding

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase code preserves the size of every proved sublist. -/
theorem encodePhaseCellsCard (ds : Finset ℕ) (x₀ ell : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (A : Finset (ℕ × ℕ)) (hA : A ⊆ phaseCells ds x₀ ell a g b) :
    (encodePhaseCells ds x₀ ell hg hx hphase a b A).card = A.card := by
  simp only [encodePhaseCells, card_map, card_subtype]
  rw [filter_eq_self.mpr hA]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The code preserves intersections of arbitrary phase sublists. -/
theorem encodePhaseCellsInter (ds : Finset ℕ) (x₀ ell : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (A B : Finset (ℕ × ℕ)) :
    encodePhaseCells ds x₀ ell hg hx hphase a b (A ∩ B) =
      encodePhaseCells ds x₀ ell hg hx hphase a b A ∩
        encodePhaseCells ds x₀ ell hg hx hphase a b B := by
  have h : (A ∩ B).subtype (fun dx => dx ∈ phaseCells ds x₀ ell a g b) =
      A.subtype (fun dx => dx ∈ phaseCells ds x₀ ell a g b) ∩
        B.subtype (fun dx => dx ∈ phaseCells ds x₀ ell a g b) := by
    ext dx
    simp
  simp only [encodePhaseCells, h, map_inter]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The empty phase sublist stays empty under the cell code. -/
theorem encodePhaseCellsEmpty (ds : Finset ℕ) (x₀ ell : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g) :
    encodePhaseCells ds x₀ ell hg hx hphase a b ∅ = ∅ := by
  simp [encodePhaseCells, Finset.subtype]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal weighted landing list, now in its common finite cell type. -/
def coloredPhaseList (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (t y : ℕ) : Finset (Fin (phaseCellCount ds x₀ ell g)) :=
  encodePhaseCells ds x₀ ell hg hx hphase a b
    (coloredPhaseTargets w ds x₀ ell L Q a g b read t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The encoded list has exactly the cardinality of its actual targets. -/
theorem coloredPhaseListCard (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (t y : ℕ) :
    (coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y).card =
      (coloredPhaseTargets w ds x₀ ell L Q a g b read t y).card :=
  encodePhaseCellsCard _ _ _ _ _ _ _ _ _
    (coloredPhaseTargetsSubset w ds x₀ ell L Q a g b read t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A fixed encoded phase cell has at most one read value at one offset. -/
theorem coloredPhaseListOneReadValue (w : ℕ → ℕ) {ds : Finset ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) {x₀ ell L Q g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (t : ℕ) {y y' : ℕ} {c : Fin (phaseCellCount ds x₀ ell g)}
    (hy : c ∈ coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y)
    (hy' : c ∈ coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y') :
    y = y' := by
  rcases mem_map.mp hy with ⟨v, hv, hvc⟩
  rcases mem_map.mp hy' with ⟨v', hv', hv'c⟩
  have heq : v = v' :=
    (phaseCellCode ds x₀ ell hg hx hphase a b).injective (hvc.trans hv'c.symm)
  subst v'
  exact coloredPhaseTargetsOneReadValue w hpos
    (by simpa using hv) (by simpa using hv')

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A read value above the height window has no actual phase target. -/
theorem coloredPhaseListEmptyAbove (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (t y : ℕ) (hy : ell < y) :
    coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y = ∅ := by
  unfold coloredPhaseList coloredPhaseTargets
  rw [raw_target_list_empty_from hy, filter_empty, encodePhaseCellsEmpty]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The exact finite alphabet of all possible lists at this offset. -/
def coloredPhaseAlphabet (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (t : ℕ) : Finset (Finset (Fin (phaseCellCount ds x₀ ell g))) :=
  insert ∅ ((range (ell + 1)).image
    (coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every admissible list is an actual read-value image, including the empty list. -/
theorem memColoredPhaseAlphabet (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L Q : ℕ)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t : ℕ)
    (z : Finset (Fin (phaseCellCount ds x₀ ell g))) :
    z ∈ coloredPhaseAlphabet w ds x₀ ell L Q hg hx hphase a b read t ↔
      ∃ y, z = coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y := by
  constructor
  · intro hz
    rcases mem_insert.mp hz with hz | hz
    · refine ⟨ell + 1, ?_⟩
      rw [hz, coloredPhaseListEmptyAbove _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
    · obtain ⟨y, _, hy⟩ := mem_image.mp hz
      exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩
    by_cases hy : y ≤ ell
    · exact mem_insert_of_mem (mem_image.mpr ⟨y, mem_range.mpr (by omega), rfl⟩)
    · rw [coloredPhaseListEmptyAbove _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
      exact mem_insert_self _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every natural read value belongs to the exact finite alphabet. -/
theorem coloredPhaseListAdmissible (w : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L Q : ℕ)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y ∈
      coloredPhaseAlphabet w ds x₀ ell L Q hg hx hphase a b read t :=
  (memColoredPhaseAlphabet _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨y, rfl⟩

section Field

variable (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase field is the literal projection of the coupled weighted budget;
its initial classes retain their original uniform weights. -/
def coloredPhaseField : ReadField (Fin Q) (phaseCellCount ds x₀ ell g) T.card :=
  readFieldFromDiscreteLaws (ModelOnePrime.uniformResidueClass Q hQ)
    (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X)
    (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q)
    (fun a i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (fun a i => coloredPhaseAlphabet w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (fun a i => coloredPhaseListAdmissible w ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (fun a => coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The field satisfies the exact list-projection contract, with its true laws. -/
theorem coloredPhaseFieldProjection :
    isListProjection
      (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
      (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X)
      (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q)
      (fun a i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a.val b (read a)
        (coloredOffsetEquiv T i).val) :=
  read_field_from_discrete_laws_is_list_projection _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
No initial residue class is discarded or renormalized by the phase field. -/
theorem coloredPhaseFieldInitialWeight (a : Fin Q) :
    (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).π a =
      (Q : ℝ)⁻¹ := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The raw joint path law is absolutely continuous against every true reference
marginal before taking the finite list projection. -/
theorem coloredPhaseFieldRawAC (a : Fin Q) (x : Fin T.card → ℕ)
    (hx : (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X.mass x ≠ 0)
    (i : Fin T.card) :
    ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q i).mass (x i) ≠ 0 :=
  coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val) x hx i

end Field
end LambertDigits.Additive
