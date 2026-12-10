import LambertDigits.Additive.ColoredPhaseRestorationSource

/-! # The literal incidence-wise wild filter of the coloured phase lists

The filter is fixed by the original class, offset and individual dilation,
before any read value is observed. No class or whole offset is discarded
because one of its possible source incidences is wild.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual weighted phase list with its fixed incidence-wise wild filter. -/
def coloredWildPhaseTargets (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) : Finset (ℕ × ℕ) :=
  (coloredPhaseTargets w ds x₀ ell L Q a g b read t y).filter
    (fun dx => ¬LambertDigits.Binary.badType P₁ k₁ (coloredSmallPart Q a t / dx.1))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The filtered model uses the same weighted colour vector and dependent rest. -/
def coloredWildModelPhaseTargets (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) (t : Offset T) : Finset (ℕ × ℕ) :=
  (coloredModelPhaseTargets w C cap upper ds T x₀ ell L Q a g b read nz t).filter
    (fun dx => ¬LambertDigits.Binary.badType P₁ k₁ (coloredSmallPart Q a t.val / dx.1))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal pre-read wild mask on the losslessly decoded individual phase cell. -/
def coloredPhaseWildMask (P₁ k₁ Q : ℕ) (ds : Finset ℕ) (x₀ ell : ℕ)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (t : ℕ) (c : Fin (phaseCellCount ds x₀ ell g)) : Prop :=
  ¬LambertDigits.Binary.badType P₁ k₁ (coloredSmallPart Q a t /
    ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val.1)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The filtered encoded list retains the original full phase-cell type. -/
def coloredWildPhaseList (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    Finset (Fin (phaseCellCount ds x₀ ell g)) :=
  (coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y).filter
    (coloredPhaseWildMask P₁ k₁ Q ds x₀ ell hg hx hphase a b t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every admissible filtered list is the literal filter of an original admissible list. -/
def coloredWildPhaseAlphabet (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t : ℕ) :
    Finset (Finset (Fin (phaseCellCount ds x₀ ell g))) :=
  (coloredPhaseAlphabet w ds x₀ ell L Q hg hx hphase a b read t).image
    (fun A => A.filter (coloredPhaseWildMask P₁ k₁ Q ds x₀ ell hg hx hphase a b t))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The filtered genuine list still has the original fixed finite alphabet. -/
theorem coloredWildPhaseListAdmissible (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a b read t y ∈
      coloredWildPhaseAlphabet w P₁ k₁ ds x₀ ell L Q hg hx hphase a b read t :=
  mem_image.mpr ⟨_,coloredPhaseListAdmissible w ds x₀ ell L Q hg hx hphase a b read t y,rfl⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The wild filter only removes cells from each original admissible list. -/
theorem coloredWildPhaseListSubset (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a b read t y ⊆
      coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y :=
  filter_subset _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The encoded incidence filter is exactly the literal filter on raw phase cells. -/
theorem coloredWildPhaseListEncode (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a b read t y =
      encodePhaseCells ds x₀ ell hg hx hphase a b
        (coloredWildPhaseTargets w P₁ k₁ ds x₀ ell L Q a g b read t y) := by
  ext c
  simp only [coloredWildPhaseList,mem_filter,coloredPhaseList,memEncodePhaseCells,
    coloredWildPhaseTargets,coloredPhaseWildMask]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every filtered raw target is still an original phase cell. -/
theorem coloredWildPhaseTargetsSubset (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q a g : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    coloredWildPhaseTargets w P₁ k₁ ds x₀ ell L Q a g b read t y ⊆ phaseCells ds x₀ ell a g b :=
  (filter_subset _ _).trans (coloredPhaseTargetsSubset w ds x₀ ell L Q a g b read t y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The filtered encoded list has precisely the true filtered-target cardinality. -/
theorem coloredWildPhaseListCard (w : ℕ → ℕ) (P₁ k₁ : ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    (coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a b read t y).card =
      (coloredWildPhaseTargets w P₁ k₁ ds x₀ ell L Q a g b read t y).card := by
  rw [coloredWildPhaseListEncode,encodePhaseCellsCard _ _ _ _ _ _ _ _ _
    (coloredWildPhaseTargetsSubset w P₁ k₁ ds x₀ ell L Q a g b read t y)]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual filtered phase path preserves the full original colour coupling. -/
def coloredWildModelPhasePath (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) (i : Fin T.card) :
    Finset (Fin (phaseCellCount ds x₀ ell g)) :=
  encodePhaseCells ds x₀ ell hg hx hphase a b
    (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz (coloredOffsetEquiv T i))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The raw-law filtered read gives exactly the genuine filtered coupled targets. -/
theorem coloredWildPhaseListAtCoupling (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) (i : Fin T.card) :
    coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a b read (coloredOffsetEquiv T i).val
      (weightedColorPath C T nz.2 i + coloredRestPath w C cap upper T (fun t => read t.val) nz.1 i) =
      coloredWildModelPhasePath w P₁ k₁ C cap upper ds T x₀ ell L Q hg hx hphase a b read nz i := by
  unfold coloredWildPhaseList
  rw [coloredPhaseListAtCoupling]
  ext c
  simp only [mem_filter,memEncodePhaseCells,coloredWildModelPhasePath,coloredWildModelPhaseTargets,
    coloredPhaseWildMask]

end LambertDigits.Additive
