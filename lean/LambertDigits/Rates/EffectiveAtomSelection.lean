import LambertDigits.Rates.EffectiveAtomChain
import LambertDigits.Rates.EffectiveAtomGeometry
import LambertDigits.Rates.ConcreteAtomSelection

/-! Actual finite card selection with explicit mantissa and elementary numerical thresholds. -/
namespace LambertDigits.Rates.Arithmetic
noncomputable section
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace OptimizedAtoms
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)

/-- The actual selected chain at one scale, under only displayed scalar inequalities. -/
theorem explicitAtomChain_of_optimizedParameters {B : ℕ}
    (hparam : HasOptimizedParameters C B) (hB : 2≤B)
    (bottom κ c₀ cstar : ℝ) (hk : 2≤κ) (hc₀ : 0<c₀) (hcstar : 0<cstar)
    (htype : ∀p:ℤ,∀q:ℕ,1≤q → c₀*(q:ℝ)^(-κ)≤|logRatio a B-(p:ℝ)/q|)
    (hθ : ∀Y,C.theta Y=atomTheta d κ (paperAtomConstant (logRatio a B) κ cstar) Y)
    (Y : ℕ) (hH : 8≤cellH d Y) (hL : (L0 d bottom Y:ℝ)≤(cellH d Y:ℝ)/8)
    (hJ : (J d B Y:ℝ)≤128*(cellH d Y:ℝ)^4)
    (htarget : (1/|(d.coeff 1:ℝ)|)*((cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ)))≤1)
    (hreserve : (128:ℝ)*((cellH d Y:ℝ)^(4+1/(2*κ))*(a:ℝ)^(-(1/2:ℝ)*cellH d Y))≤1)
    (hlower : 4*(a:ℝ)^(-(L0 d bottom Y:ℝ))≤log a*(1/logRatio a B+1)^(-1/(2*κ)))
    (hgapSmall : 5*(a:ℝ)^(-(cellH d Y:ℝ))<1/|(d.coeff 1:ℝ)|)
    (hwindow : logRatio a B*((LambertDigits.Rates.explicitMantissaThreshold κ c₀:ℝ)+3)≤(cellH d Y:ℝ)) :
    ∀s:ℕ,∀w:C.Remainder Y s,∀vbar:ℤ,∀x:C.Source Y,
      Nonempty (LambertDigits.Rates.EffectiveAtoms.ModelData.ExplicitActualAtomChain C B Y s w (logRatio a B)
        (logRatio_pos d.two_le_a hB) vbar (L0 d bottom Y) (atomK d bottom κ Y)
        (cstar*varrho d Y*cellH d Y) x κ c₀
        (by exact_mod_cast (show 1<a by have := d.two_le_a;omega)) hk hc₀ htype) := by
  let angle := logRatio a B
  have hangle : 0<angle := logRatio_pos d.two_le_a hB
  have ha : 1<(a:ℝ) := by exact_mod_cast (show 1<a by have := d.two_le_a;omega)
  have ha₀ : 0<(a:ℝ) := by linarith
  have hκ : 0<κ := by linarith
  let CT : ℝ := 1/|(d.coeff 1:ℝ)|
  have hCT : 0<CT := one_div_pos.mpr (abs_pos.mpr (exceptional_constant_ne_zero d))
  let CK : ℝ := 1/angle+1
  have hCK : 0<CK := by dsimp [CK]; positivity
  let T := LambertDigits.Rates.explicitMantissaThreshold κ c₀
  have hnormalized := atomNormalizedMajorant_le_at d bottom κ CT hCT.le B Y
    htarget hreserve hH hL hJ
  have hwidth := paper_actual_width_at d bottom κ CT CK hκ hCT.le hCK hB Y
    hlower hnormalized (by omega)
  have hgap := paper_actual_gap_at d bottom κ CT CT hκ hCT.le hB Y
    hgapSmall hnormalized hL hH
  have hlarge : ∀vbar k:ℤ,T+1≤cellWindowLength angle (mu d Y) vbar (cellH d Y) k := by
    intro vbar k
    have hh := (cellWindowLength_bounds hangle (mu d Y) vbar (cellH d Y) k).1
    have hd : (T:ℝ)+3≤(cellH d Y:ℝ)/angle := (le_div_iff₀ hangle).mpr (by nlinarith only [hwindow])
    exact_mod_cast (show (T:ℝ)+1≤cellWindowLength angle (mu d Y) vbar (cellH d Y) k by linarith)
  intro s w vbar x
  let L0 := L0 d bottom Y
  let k := atomK d bottom κ Y
  let τ : ℝ := cstar * varrho d Y * cellH d Y
  let S := C.actualCardSelection Y s w angle vbar L0 k τ x
  have hH0 : 0 < poissonCellHeight (C.mean Y) := by
    rw [mean_eq_optimized C hparam]
    exact lt_of_lt_of_le (by decide : 0 < 8) hH
  have hHeq : poissonCellHeight (C.mean Y) = cellH d Y := by
    rw [mean_eq_optimized C hparam]
    rfl
  have hlength (c : C.ActualCell Y angle) :
      T ≤ cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 ∧
      0 < cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 ∧
      (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 : ℝ) ≤
        CK * cellH d Y := by
    have hlarge' : T + 1 ≤ cellWindowLength angle (C.mean Y) vbar
        (poissonCellHeight (C.mean Y)) c.2 := by
      rw [hHeq, mean_eq_optimized C hparam]
      exact hlarge vbar c.2
    have hupper := cellWindowLength_le_mul_height hangle (C.mean Y) vbar
      (show 1 ≤ poissonCellHeight (C.mean Y) by omega) (c.2 : ℤ)
    exact ⟨by omega, by omega, hupper.trans_eq (by rw [hHeq])⟩
  have hpivot (i : Fin S.ordered.length) :
      -angle * (ell d Y : ℝ) + 2 * mu d Y ≤
        (S.heightOf (S.ordered.get i) : ℝ) ∧
      (S.heightOf (S.ordered.get i) : ℝ) ≤ -4 * (cellH d Y : ℝ) := by
    have hh := C.actualCardSelection_height_bounds Y s w angle vbar L0 k τ x hH0 i
    constructor
    · calc
        _ = -angle * (C.L Y : ℝ) + 2 * C.mean Y := by
          rw [hparam.L_eq, mean_eq_optimized C hparam]
        _ ≤ _ := hh.1
    · exact hh.2.trans_eq (by rw [hHeq])
  let tail := fun i : Fin S.ordered.length => atomTailAt a κ
    (cellH d Y) L0 (J d B Y) (S.heightOf (S.ordered.get i))
  let pivotEnvelope := fun i : Fin S.ordered.length =>
    atomRhoMax a L0 * (a : ℝ) ^ S.heightOf (S.ordered.get i)
  have hiota : (1 / (B : ℝ)^C.L Y) / |(d.coeff 1 : ℝ)| =
      CT / (B : ℝ)^(ell d Y) := by
    rw [hparam.L_eq]
    dsimp only [CT]
    ring
  refine ⟨{
    R := S.ordered.length
    cell := fun i => (S.ordered.get i).1
    rank := fun i => (S.ordered.get i).2
    opened := fun i => S.opened i
    length_eq := C.actualCardSelection_length Y s w angle vbar L0 k τ x
    rank_not_opened := S.current_not_opened
    opened_mono := fun i j hji c => S.opened_monotone (Nat.le_of_lt hji) c
    earlier_opened := fun i j hji => S.earlier_opened j i hji
    window_large := fun c => (hlength c).1
    free_cards := ?_
    H := pivotEnvelope
    tail := tail
    gap := ?_
    values_le := ?_
    hidden_le := ?_
    width_le := ?_
    budget_le := ?_
  }⟩
  · intro i u hu
    have hh := S.free_height_bounds i.val hu
    have hh₁ : (S.base (S.ordered.get i).1 : ℝ) - 2 * S.H ≤
        (S.height (S.ordered.get i).1 u : ℝ) := by exact_mod_cast hh.1
    have hh₂ : (S.height (S.ordered.get i).1 u : ℝ) ≤
        (S.base (S.ordered.get i).1 : ℝ) + S.H := by exact_mod_cast hh.2
    have hbase : (S.base (S.ordered.get i).1 : ℝ) =
        gridCellLower (poissonCellHeight (C.mean Y)) (S.ordered.get i).1.2 := by
      change (((poissonCellHeight (C.mean Y) : ℤ) * ((S.ordered.get i).1.2 : ℤ) : ℤ) : ℝ) = _
      simp only [Int.cast_mul, Int.cast_natCast, gridCellLower]
    rw [hbase] at hh₁ hh₂
    exact ⟨hh₁, hh₂⟩
  · intro i
    have hh := hgap (S.heightOf (S.ordered.get i)) _ (le_of_eq hiota)
      (hpivot i).1 (hpivot i).2
    exact hh
  · intro i u
    have hm := (C.actualCellMantissa_bounds Y s w angle vbar L0 ha (S.ordered.get i).1
      (u.val : ℕ)).2
    rw [← C.actualMemberMantissa_profile_eq] at hm
    have hh := mul_le_mul_of_nonneg_left hm
      (zpow_pos ha₀ (S.heightOf (S.ordered.get i))).le
    exact hh.trans_eq (mul_comm _ _)
  · intro i σ
    have hh := C.actualCardSelection_hidden_le Y s w angle vbar L0 k τ x hH0 ha i σ
    dsimp only at hh
    dsimp only [tail]
    rw [atomTailAt_eq_zpow]
    have hkEq : atomGap (a : ℝ) κ (cellH d Y) L0 = k := rfl
    rw [hkEq, ← hHeq]
    have hJ : J d B Y = C.J Y := (congrFun hparam.J_eq Y).symm
    rw [hJ]
    exact hh
  · intro i
    exact hwidth _ (hlength (S.ordered.get i).1).2.1 (hlength (S.ordered.get i).1).2.2
      (S.heightOf (S.ordered.get i)) _ (le_of_eq hiota) (hpivot i).1
  · intro i
    have hf := S.free_card_ge i
    have hthreshold : S.threshold (S.ordered.get i).1 =
        cstar * varrho d Y * cellH d Y := rfl
    rw [hthreshold] at hf
    have hf' : cstar * varrho d Y * cellH d Y ≤
        ((Fintype.card (C.ActualCellSites Y s w angle vbar L0 (S.ordered.get i).1) -
          (S.opened i (S.ordered.get i).1).card : ℕ) : ℝ) := by
      simpa only [card_sdiff_of_subset (subset_univ _), card_univ] using hf
    have hh := paper_atom_factor_le hk hCK hcstar (varrho_pos d Y)
      (by omega : 0 < cellH d Y)
      (hlength (S.ordered.get i).1).2.1 (hlength (S.ordered.get i).1).2.2 hf'
    rw [hθ]
    exact hh

end OptimizedAtoms
end
end LambertDigits.Rates.Arithmetic
