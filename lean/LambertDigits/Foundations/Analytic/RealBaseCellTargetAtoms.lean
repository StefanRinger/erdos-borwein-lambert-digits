import LambertDigits.Foundations.Analytic.RealCellAtomSelection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteAtomSelection
import LambertDigits.Foundations.Analytic.RealBaseRowRawAtoms

/-! Full raw-fiber arbitrary separated-target atoms on the actual real-source cell protocol.
The row values and the raw height/outside protocol are the original ones. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:atom, the genuine shared-protocol separated-target-fiber
bound from explicit deterministic width/gap bounds, for the literal real target base B>0. These inputs are
numerical inequalities, not an atom or conditional-probability premise.
-/
theorem realBaseCellRawTargetAtom
    {a D L J H : ℕ} {B : ℝ} (data : MStarDataDiv a) (s : ℕ)
    {angle μ : ℝ} {vbar : ℤ}
    (ha : 0 < angle) (hμ : 36 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hHeq : H = poissonCellHeight μ) (hLJ : L ≤ J)
    (W : ↥(realCellReadWindow D J) → LambertDigits.Normality.Divergence.Exponential.PaperEcapRestRecord D)
    (L0 : ℕ) {κ c₀ cstar rho : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (hcstar : 0 < cstar) (hrho : 0 < rho) (hB : 0 < B)
    (haBase : 1 < (a : ℝ)) (hlog : Real.log a * angle = Real.log B)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |angle - (p : ℝ) / q|)
    (width gap : ℝ)
    (hlarge : ∀ c ∈ paperCellNumbers angle μ L H,
      mantissaThreshold haBase hk hc₀ htype + 1 ≤ cellWindowLength angle μ vbar H c)
    (hwidth : ∀ K : ℕ, 0 < K → (K : ℝ) ≤ (1 / angle + 1) * H →
      ∀ q : ℤ, -angle * (L : ℝ) + 2 * μ ≤ (q : ℝ) →
      (width / |(data.coeff 1 : ℝ)| +
        atomTailAt a κ H L0 J q) / (a : ℝ) ^ q ≤
          atomRhoMin a L0 * Real.log a * cellWidth κ K)
    (hgap : ∀ q : ℤ, -angle * (L : ℝ) + 2 * μ ≤ (q : ℝ) → (q : ℝ) ≤ -4 * (H : ℝ) →
      atomRhoMax a L0 * (a : ℝ) ^ q + atomTailAt a κ H L0 J q <
        gap / |(data.coeff 1 : ℝ)|)
    (x₀ : ↥(realCellReadWindow D J) → ℕ) (targets : ↥(Ioc (D / 2) D) → Set ℝ)
    (htargets : ∀ r, SeparatedIntervalCover (targets r) width gap) :
    let hμ0 : 0 ≤ μ := by linarith
    let G := realCellReadGeometry data s ha hμ0 hv0 hvμ hH hLJ W L0
    let raw := realRawCellProtocol data s ha hμ0 hv0 hvμ hH hLJ W L0
    weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
      {x | raw x = raw x₀ ∧ ∀ r, G.actualRowValue a B (realDecodedRowCoefficient data s W) x r ∈ targets r} ≤
      weightedEventMass (poissonProductWeight (fun _ : ↥(realCellReadWindow D J) => μ))
        {x | raw x = raw x₀} *
        (paperAtomConstant angle κ cstar * cellWidth κ H / rho) ^
          (∑ r : ↥(Ioc (D / 2) D),
            realRowPivotCount data s ha hμ0 hv0 hvμ hH hLJ W L0 (atomGap a κ H L0)
              (cstar * rho * H) x₀ r.property) := by
  subst H
  let hμ0 : 0 ≤ μ := by linarith
  let H := poissonCellHeight μ
  let k := atomGap (a : ℝ) κ H L0
  let τ : ℝ := cstar * rho * H
  let S := realCellCardSelection data s ha hμ0 hv0 hvμ hH hLJ W L0 k τ x₀
  let G := realCellReadGeometry data s ha hμ0 hv0 hvμ hH hLJ W L0
  let q := realCellHeight data s ha hμ0 hv0 hvμ hH hLJ W L0 x₀
  let e := realCellMemberExponent data s ha hμ0 hv0 hvμ hH hLJ W L0
  let A := RealCellMemberSites data s ha hμ0 hv0 hvμ hH hLJ W L0
  let θ := paperAtomConstant angle κ cstar * cellWidth κ H / rho
  let envelope := fun i : Fin S.ordered.length => atomRhoMax a L0 * (a : ℝ) ^ S.heightOf (S.ordered.get i)
  let tail := fun i : Fin S.ordered.length => atomTailAt a κ H L0 J (S.heightOf (S.ordered.get i))
  have hθ : 0 ≤ θ := div_nonneg
    (mul_nonneg (paperAtomConstant_pos ha hcstar).le (cellWidth_pos hH).le) hrho.le
  have hlength (c : RealCellIndex D L H angle μ) :
      mantissaThreshold haBase hk hc₀ htype ≤ cellWindowLength angle μ vbar H c.2.val ∧
      0 < cellWindowLength angle μ vbar H c.2.val ∧
      (cellWindowLength angle μ vbar H c.2.val : ℝ) ≤ (1 / angle + 1) * H := by
    have hb := hlarge c.2.val c.2.property
    change mantissaThreshold haBase hk hc₀ htype + 1 ≤ cellWindowLength angle μ vbar H c.2.val at hb
    exact ⟨by omega, by omega, cellWindowLength_le_mul_height ha μ vbar (by omega) c.2.val⟩
  have hindex (c : RealCellIndex D L H angle μ) (u : A c) :
      ((G.jmap c u : ℕ) : ℤ) = cellWindowStart angle μ vbar H c.2.val + (u.val : ℕ) := by
    rw [show ((G.jmap c u : ℕ) : ℤ) = realCellPosition angle μ vbar H c.2.val u.val from
      realCellRowIndexCast data s ha hμ0 hv0 hvμ hH hLJ W L0 c u]
    rfl
  have hprofile (c : RealCellIndex D L H angle μ) (u : A c) :
      realCellExponentProfile data s ha hμ0 hv0 hvμ hH hLJ W L0 c (G.jmap c u : ℕ) = e c u - vbar := by
    rw [show ((G.jmap c u : ℕ) : ℤ) = realCellPosition angle μ vbar H c.2.val u.val from
      realCellRowIndexCast data s ha hμ0 hv0 hvμ hH hLJ W L0 c u]
    exact realCellExponentProfileSpec data s ha hμ0 hv0 hvμ hH hLJ W L0 c u
  have hh := realBaseRowsRawFiberTargetAtom G hB haBase hk hc₀ hlog htype hμ vbar
    (fun c => gridCellLower H c.2.val) e q
    (realDecodedRowCoefficient data s W) (fun _ => (data.coeff 1 : ℝ))
    (fun _ => exceptional_constant_ne_zero data)
    (fun c u => (realCellMemberExponentSpec data s ha hμ0 hv0 hvμ hH hLJ W L0 c u).1)
    (outsideCounts A G.loc x₀) targets width gap htargets
    (fun i : Fin S.ordered.length => (S.ordered.get i).1)
    (fun i => (S.ordered.get i).2) (fun i => S.opened i) S.current_not_opened
    (fun i j hji c => S.opened_monotone (Nat.le_of_lt hji) c)
    (fun i j hji => S.earlier_opened j i hji)
    (fun c => cellWindowStart angle μ vbar H c.2.val)
    (fun c => cellWindowLength angle μ vbar H c.2.val)
    (realCellExponentProfile data s ha hμ0 hv0 hvμ hH hLJ W L0)
    (fun _ u => u.val) (fun _ => Subtype.val_injective) hindex hprofile
    (fun c => (hlength c).1)
    (fun _ => (a : ℝ) ^ (-(L0 : ℝ)))
    (fun _ => Real.rpow_pos_of_pos (by linarith : 0 < (a : ℝ)) _)
    (fun c j hj => (realCellProfileMantissaBounds data s ha hμ0 hv0 hvμ hH hLJ W L0 haBase c _).1)
    (fun c u => realCellPositionInCell ha μ vbar H c.2.val u.val)
    (by
      intro i u hu
      have hb := S.free_height_bounds i.val hu
      have hlo : (S.base (S.ordered.get i).1 : ℝ) - 2 * H ≤
          (S.height (S.ordered.get i).1 u : ℝ) := by exact_mod_cast hb.1
      have hhi : (S.height (S.ordered.get i).1 u : ℝ) ≤
          (S.base (S.ordered.get i).1 : ℝ) + H := by exact_mod_cast hb.2
      have he : (S.base (S.ordered.get i).1 : ℝ) = gridCellLower H (S.ordered.get i).1.2.val := by
        simp only [S, realCellCardSelection, gridCellLower, Int.cast_mul, Int.cast_natCast, H]
      rw [he] at hlo hhi
      exact ⟨hlo,hhi⟩)
    envelope tail
    (by
      intro i
      have hb := realCellCardSelectionHeightBounds data s ha hμ0 hv0 hvμ hH hLJ W L0 k τ x₀ i
      exact hgap _ hb.1 hb.2)
    (by
      intro i u
      have hm := (realCellProfileMantissaBounds data s ha hμ0 hv0 hvμ hH hLJ W L0 haBase
        (S.ordered.get i).1 (realCellPosition angle μ vbar H (S.ordered.get i).1.2.val u.val)).2
      rw [← realCellMemberMantissaEqProfile] at hm
      have ht := mul_le_mul_of_nonneg_left hm
        (zpow_pos (by linarith : 0 < (a : ℝ)) (S.heightOf (S.ordered.get i))).le
      exact ht.trans_eq (mul_comm _ _))
    (by
      intro i σ
      have ht := realCellCardSelectionHiddenLe data s ha hμ0 hv0 hvμ hH hLJ W L0 k τ x₀ haBase i σ
      dsimp only at ht
      dsimp only [tail]
      rw [atomTailAt_eq_zpow]
      exact ht)
    (by
      intro i
      have hb := realCellCardSelectionHeightBounds data s ha hμ0 hv0 hvμ hH hLJ W L0 k τ x₀ i
      exact hwidth _ (hlength (S.ordered.get i).1).2.1 (hlength (S.ordered.get i).1).2.2 _ hb.1)
    θ hθ
    (by
      intro i
      have hf := S.free_card_ge i
      change τ ≤ _ at hf
      have hf' : cstar * rho * H ≤
          ((Fintype.card (A (S.ordered.get i).1) - (S.opened i (S.ordered.get i).1).card : ℕ) : ℝ) := by
        simpa only [τ, card_sdiff_of_subset (subset_univ _), card_univ] using hf
      exact paper_atom_factor_le hk (by positivity : 0 < 1 / angle + 1) hcstar hrho hH
        (hlength (S.ordered.get i).1).2.1 (hlength (S.ordered.get i).1).2.2 hf')
  dsimp only at hh ⊢
  have hraw (x : ↥(realCellReadWindow D J) → ℕ) :=
    realCellReadGeometryRawProtocol data s ha hμ0 hv0 hvμ hH hLJ W L0 x
  have hrawfun : rawCellProtocol A G.loc (G.countOffset angle vbar) =
      realRawCellProtocol data s ha hμ0 hv0 hvμ hH hLJ W L0 := funext hraw
  change weightedEventMass _
      {x | rawCellProtocol A G.loc (G.countOffset angle vbar) x = _ ∧
        ∀ r, G.actualRowValue a B (realDecodedRowCoefficient data s W) x r ∈ targets r} ≤
    weightedEventMass _ {x | rawCellProtocol A G.loc (G.countOffset angle vbar) x = _} * _ at hh
  rw [hrawfun] at hh
  have hrecord : ((fun c => valueMultiset (q c)), outsideCounts A G.loc x₀) =
      realRawCellProtocol data s ha hμ0 hv0 hvμ hH hLJ W L0 x₀ := rfl
  rw [hrecord] at hh
  have hcount := realCellCardSelectionLength data s ha hμ0 hv0 hvμ hH hLJ W L0 k τ x₀
  rw [show S.ordered.length = _ from hcount] at hh
  exact hh

end
#print axioms realBaseCellRawTargetAtom
end LambertDigits.Foundations.Analytic
