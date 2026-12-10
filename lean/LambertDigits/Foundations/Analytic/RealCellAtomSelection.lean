import LambertDigits.Foundations.Analytic.RealCellAtomGeometry
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteSelection

/-! Concrete cards and mantissas on the unchanged real Ecap protocol. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {a D L J H : ℕ} (data : MStarDataDiv a) (s : ℕ)
variable {angle μ : ℝ} {vbar : ℤ}
variable (ha : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
variable (hH : 0 < H) (hLJ : L ≤ J)
variable (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D) (L0 : ℕ)

/-- Paper: X:atom, the original member exponents,
extended by zero only outside the actual member positions.
-/
def realCellExponentProfile (c : RealCellIndex D L H angle μ) (j : ℤ) : ℤ :=
  if h : ∃ u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c,
      realCellPosition angle μ vbar H c.2.val u.val = j then
    realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0 c h.choose - vbar
  else 0

/-- Paper: X:atom, exact original exponent at every actual member.
-/
theorem realCellExponentProfileSpec (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) :
    realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c
      (realCellPosition angle μ vbar H c.2.val u.val) =
        realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0 c u - vbar := by
  have h : ∃ v : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c,
      realCellPosition angle μ vbar H c.2.val v.val =
        realCellPosition angle μ vbar H c.2.val u.val := ⟨u,rfl⟩
  rw [realCellExponentProfile, dif_pos h]
  have he : h.choose = u := Subtype.ext
    (realCellPositionInjective angle μ vbar H c.2.val h.choose_spec)
  rw [he]

/-- Paper: X:atom, the full profile obeys the actual membership tolerance.
-/
theorem realCellExponentProfileAbsLe (c : RealCellIndex D L H angle μ) (j : ℤ) :
    |realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c j| ≤ (L0 : ℤ) := by
  unfold realCellExponentProfile
  split_ifs with h
  · exact (realCellMemberExponentSpec data s ha hμ hv0 hvμ hH hLJ W L0 c h.choose).2
  · simp

/-- Paper: X:atom, literal positive lower and upper mantissa bounds on the full cell.
-/
theorem realCellProfileMantissaBounds (haBase : 1 < (a : ℝ))
    (c : RealCellIndex D L H angle μ) (j : ℤ) :
    (a : ℝ) ^ (-(L0 : ℝ)) ≤
      powerMantissaValue a angle (realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c) j ∧
    powerMantissaValue a angle (realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c) j ≤
      (a : ℝ) ^ ((L0 : ℝ) + 1) := by
  have he := abs_le.mp (realCellExponentProfileAbsLe data s ha hμ hv0 hvμ hH hLJ W L0 c j)
  have hel : -(L0 : ℝ) ≤
      (realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c j : ℝ) := by exact_mod_cast he.1
  have heu : (realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c j : ℝ) ≤ (L0 : ℝ) :=
    by exact_mod_cast he.2
  unfold powerMantissaValue
  exact ⟨Real.rpow_le_rpow_of_exponent_le haBase.le (by linarith [xi_nonneg angle j]),
    Real.rpow_le_rpow_of_exponent_le haBase.le (by linarith [xi_lt_one angle j])⟩

/-- Paper: X:atom, the kernel mantissa is the same full profile at the actual row index.
-/
theorem realCellMemberMantissaEqProfile (c : RealCellIndex D L H angle μ)
    (u : RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c) :
    (realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).memberMantissa a angle vbar
      (realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0) c u =
      powerMantissaValue a angle (realCellExponentProfile data s ha hμ hv0 hvμ hH hLJ W L0 c)
        (realCellPosition angle μ vbar H c.2.val u.val) := by
  change powerMantissaValue a angle (fun _ =>
      realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0 c u - vbar)
        ((realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u : ℕ) : ℤ) = _
  rw [realCellRowIndexCast]
  unfold powerMantissaValue
  rw [realCellExponentProfileSpec]

/-- Paper: X:atom, deterministic selection of the actual cards, reserves and ordered pivots.
-/
def realCellCardSelection (k : ℕ) (τ : ℝ) (x : ↥(realCellReadWindow D J) → ℕ) :
    CellSelection (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0) where
  base := fun c => (H : ℤ) * c.2.val
  height := realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x
  label := fun c u => (realCellRowIndex data s ha hμ hv0 hvμ hH hLJ W L0 c u : ℕ)
  H := H
  k := k
  L0 := L0
  threshold := fun _ => τ

/-- Paper: X:atom, the selected chain length is exactly the the corresponding statement sum of actual P_d.
-/
theorem realCellCardSelectionLength (k : ℕ) (τ : ℝ) (x : ↥(realCellReadWindow D J) → ℕ) :
    (realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.length =
      ∑ r : ↥(Ioc (D / 2) D), realRowPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x r.property := by
  rw [CellSelection.ordered_length_pivots]
  have he : (∑ c : RealCellIndex D L H angle μ,
      paperCellPivotCount (univ : Finset (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0 c))
        (realCellHeight data s ha hμ hv0 hvμ hH hLJ W L0 x c) ((H : ℤ) * c.2.val) H k L0 τ) =
      ∑ c : RealCellIndex D L H angle μ,
        realCellPivotCount data s ha hμ hv0 hvμ hH hLJ W L0 k τ x c.1.property c.2.property := by
    apply sum_congr rfl
    intro c hc
    exact realCellPivotCountSubtype data s ha hμ hv0 hvμ hH hLJ W L0 k τ x c
  dsimp only [realCellCardSelection]
  rw [he, Fintype.sum_prod_type]
  rfl

/-- Paper: X:atom, distinct full cells in one row have distinct grid bases.
-/
theorem realCellCardSelectionBaseInjective (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ) (c c' : RealCellIndex D L H angle μ)
    (hr : c.1 = c'.1)
    (hb : (realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).base c =
      (realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).base c') : c = c' := by
  apply Prod.ext hr
  apply Subtype.ext
  have hHz : (H : ℤ) ≠ 0 := by exact_mod_cast hH.ne'
  exact mul_left_cancel₀ hHz hb

/-- Paper: X:atom, the actual reserve uses at most the literal J positive read positions.
-/
theorem realCellCardSelectionReserveCardLe (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ)
    (i : Fin (realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.length) :
    ((realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).rowReserve Prod.fst i).card ≤ J := by
  exact (card_le_card inter_subset_left).trans
    ((realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).rowCards_card_le
      ((realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.get i).1.1)

/-- Paper: X:atom, every actual selected pivot lies in the paper's height range.
-/
theorem realCellCardSelectionHeightBounds (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ)
    (i : Fin (realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.length) :
    -angle * (L : ℝ) + 2 * μ ≤
      ((realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).heightOf
        ((realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.get i) : ℝ) ∧
      ((realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).heightOf
        ((realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.get i) : ℝ) ≤ -4 * (H : ℝ) := by
  let S := realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x
  let v := S.ordered.get i
  have hb := S.selected_height_bounds ((S.mem_ordered v).mp (S.ordered.get_mem i))
  have hcell := (mem_paperCellNumbers_iff hH (v.1.2 : ℤ)).mp v.1.2.property
  have hb1 : (S.base v.1 : ℝ) ≤ (S.heightOf v : ℝ) := by exact_mod_cast hb.1
  have hb2 : (S.heightOf v : ℝ) + (k : ℝ) + 1 ≤ (S.base v.1 : ℝ) + (H : ℝ) := by
    exact_mod_cast hb.2
  have he : (S.base v.1 : ℝ) = gridCellLower H v.1.2 := by
    simp only [S, realCellCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast]
  rw [he] at hb1 hb2
  have hk : (0 : ℝ) ≤ k := by positivity
  exact ⟨hcell.1.trans hb1, by linarith [hcell.2]⟩

/-- Paper: X:atom, the actual hidden row tail from the same deterministic selection.
-/
theorem realCellCardSelectionHiddenLe (k : ℕ) (τ : ℝ)
    (x : ↥(realCellReadWindow D J) → ℕ) (haBase : 1 < (a : ℝ))
    (i : Fin (realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x).ordered.length)
    (σ : CellPermutations (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0)) :
    let S := realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x
    towerHiddenValue (RealCellMemberSites data s ha hμ hv0 hvμ hH hLJ W L0) Prod.fst
      (a : ℝ) S.heightOf
      ((realCellReadGeometry data s ha hμ hv0 hvμ hH hLJ W L0).memberMantissa a angle vbar
        (realCellMemberExponent data s ha hμ hv0 hvμ hH hLJ W L0))
      (S.opened i) (S.ordered.get i) σ ≤
      atomRhoMax a L0 * (a : ℝ) ^ S.heightOf (S.ordered.get i) *
        ((a : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) / (1 - (a : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
          (J : ℝ) * (a : ℝ) ^ (-(H : ℤ))) := by
  dsimp only
  let S := realCellCardSelection data s ha hμ hv0 hvμ hH hLJ W L0 k τ x
  apply S.hidden_value_le Prod.fst (fun c => dvd_mul_right _ _)
    (realCellCardSelectionBaseInjective data s ha hμ hv0 hvμ hH hLJ W L0 k τ x)
    haBase (Real.rpow_nonneg (by linarith : 0 ≤ (a : ℝ)) _) _ ?_ i σ J
    (realCellCardSelectionReserveCardLe data s ha hμ hv0 hvμ hH hLJ W L0 k τ x i)
  intro c u
  rw [realCellMemberMantissaEqProfile]
  exact (realCellProfileMantissaBounds data s ha hμ hv0 hvμ hH hLJ W L0 haBase c _).2

end
end LambertDigits.Foundations.Analytic
