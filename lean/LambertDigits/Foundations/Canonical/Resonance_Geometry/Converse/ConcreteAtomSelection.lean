import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteSelection
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcreteAtomChain
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.WindowLengths
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.GainScales

/-!
# The actual atom chain at the literal parameter functions

The selected cards, global order, opened sets, reserve, exact hidden
sum, target gap, normalized width and free-card budget are all constructed.
Only the standard finite-type hypothesis and the displayed parameter
identities are inputs.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def paperAtomConstant (angle κ cstar : ℝ) : ℝ :=
  4 * Real.exp 7 * (1 / angle + 1) ^ (1 - 1 / (2 * κ)) / cstar

theorem paperAtomConstant_pos {angle κ cstar : ℝ} (hangle : 0 < angle)
    (hcstar : 0 < cstar) : 0 < paperAtomConstant angle κ cstar := by
  unfold paperAtomConstant
  positivity

theorem atomTailAt_eq_zpow (a κ : ℝ) (H L0 J : ℕ) (q : ℤ) :
    atomTailAt a κ H L0 J q = atomRhoMax a L0 * a ^ q *
      (a ^ (-((atomGap a κ H L0 + 1 : ℕ) : ℤ)) /
          (1 - a ^ (-((atomGap a κ H L0 + 1 : ℕ) : ℤ))) +
        (J : ℝ) * a ^ (-(H : ℤ))) := by
  unfold atomTailAt atomTailBracket
  have hgap : a ^ (-(atomGap a κ H L0 : ℝ) - 1) =
      a ^ (-((atomGap a κ H L0 + 1 : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hH : a ^ (-(H : ℝ)) = a ^ (-(H : ℤ)) := by
    rw [← Real.rpow_intCast]
    simp
  rw [hgap, hH]

namespace ExponentialData

variable {a : ℕ} {d : MStarData a} (C : ExponentialData d)

theorem actualAtomChain_of_paperParameters {eta : ℝ} {B : ℕ}
    (hparam : C.PaperParameter eta B) (heta : 0 < eta) (hB : 2 ≤ B)
    (κ c₀ cstar : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀) (hcstar : 0 < cstar)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    (hθ : ∀ Y, C.theta Y = ExponentialParameters.atomTheta d κ
      (paperAtomConstant (logRatio a B) κ cstar) Y) :
    ∀ᶠ Y in atTop, ∀ s : ℕ, ∀ w : C.Remainder Y s, ∀ vbar : ℤ, ∀ x : C.Source Y,
      Nonempty (C.ActualAtomChain B Y s w (logRatio a B)
        (logRatio_pos d.two_le_a hB) vbar (ExponentialParameters.L0 Y)
        (ExponentialParameters.atomK d κ Y)
        (cstar * ExponentialParameters.varrho Y * ExponentialParameters.cellH d Y) x
        κ c₀ (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)) hk hc₀ htype) := by
  let angle := logRatio a B
  have hangle : 0 < angle := logRatio_pos d.two_le_a hB
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : 0 < (a : ℝ) := by linarith
  have hκ : 0 < κ := by linarith
  let CT : ℝ := 1 / |(d.coeff 1 : ℝ)|
  have hCT : 0 < CT := one_div_pos.mpr (abs_pos.mpr (exceptional_constant_ne_zero d))
  let CK : ℝ := 1 / angle + 1
  have hCK : 0 < CK := by dsimp only [CK]; positivity
  let T := mantissaThreshold ha hk hc₀ htype
  filter_upwards [ExponentialParameters.paper_actual_width_eventually d hκ hCT.le hCK heta hB,
    ExponentialParameters.paper_actual_gap_eventually d hκ hCT.le hCT heta hB,
    ExponentialParameters.cellWindowLength_large_eventually d hangle (T + 1),
    (ExponentialParameters.cellH_tendsto d).eventually_ge_atTop 1]
    with Y hwidth hgap hlarge hH
  intro s w vbar x
  let L0 := ExponentialParameters.L0 Y
  let k := ExponentialParameters.atomK d κ Y
  let τ : ℝ := cstar * ExponentialParameters.varrho Y * ExponentialParameters.cellH d Y
  let S := C.actualCardSelection Y s w angle vbar L0 k τ x
  have hH0 : 0 < poissonCellHeight (C.mean Y) := by
    rw [C.mean_eq_paper hparam]
    exact lt_of_lt_of_le (by decide : 0 < 1) hH
  have hHeq : poissonCellHeight (C.mean Y) = ExponentialParameters.cellH d Y := by
    rw [C.mean_eq_paper hparam]
    rfl
  have hlength (c : C.ActualCell Y angle) :
      T ≤ cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 ∧
      0 < cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 ∧
      (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 : ℝ) ≤
        CK * ExponentialParameters.cellH d Y := by
    have hlarge' : T + 1 ≤ cellWindowLength angle (C.mean Y) vbar
        (poissonCellHeight (C.mean Y)) c.2 := by
      rw [hHeq, C.mean_eq_paper hparam]
      exact hlarge vbar c.2
    have hupper := cellWindowLength_le_mul_height hangle (C.mean Y) vbar
      (show 1 ≤ poissonCellHeight (C.mean Y) by omega) (c.2 : ℤ)
    exact ⟨by omega, by omega, hupper.trans_eq (by rw [hHeq])⟩
  have hpivot (i : Fin S.ordered.length) :
      -angle * (ExponentialParameters.ell Y : ℝ) + 2 * ExponentialParameters.mu d Y ≤
        (S.heightOf (S.ordered.get i) : ℝ) ∧
      (S.heightOf (S.ordered.get i) : ℝ) ≤ -4 * (ExponentialParameters.cellH d Y : ℝ) := by
    have hh := C.actualCardSelection_height_bounds Y s w angle vbar L0 k τ x hH0 i
    constructor
    · calc
        _ = -angle * (C.L Y : ℝ) + 2 * C.mean Y := by
          rw [hparam.L_eq, C.mean_eq_paper hparam]
        _ ≤ _ := hh.1
    · exact hh.2.trans_eq (by rw [hHeq])
  let tail := fun i : Fin S.ordered.length => atomTailAt a κ
    (ExponentialParameters.cellH d Y) L0 (ExponentialParameters.J eta B Y) (S.heightOf (S.ordered.get i))
  let pivotEnvelope := fun i : Fin S.ordered.length =>
    atomRhoMax a L0 * (a : ℝ) ^ S.heightOf (S.ordered.get i)
  have hiota : (1 / (B : ℝ)^C.L Y) / |(d.coeff 1 : ℝ)| =
      CT / (B : ℝ)^(ExponentialParameters.ell Y) := by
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
    have hkEq : atomGap (a : ℝ) κ (ExponentialParameters.cellH d Y) L0 = k := rfl
    rw [hkEq, ← hHeq, ← hparam.J_eq]
    exact hh
  · intro i
    exact hwidth _ (hlength (S.ordered.get i).1).2.1 (hlength (S.ordered.get i).1).2.2
      (S.heightOf (S.ordered.get i)) _ (le_of_eq hiota) (hpivot i).1
  · intro i
    have hf := S.free_card_ge i
    have hthreshold : S.threshold (S.ordered.get i).1 =
        cstar * ExponentialParameters.varrho Y * ExponentialParameters.cellH d Y := rfl
    rw [hthreshold] at hf
    have hf' : cstar * ExponentialParameters.varrho Y * ExponentialParameters.cellH d Y ≤
        ((Fintype.card (C.ActualCellSites Y s w angle vbar L0 (S.ordered.get i).1) -
          (S.opened i (S.ordered.get i).1).card : ℕ) : ℝ) := by
      simpa only [card_sdiff_of_subset (subset_univ _), card_univ] using hf
    have hh := paper_atom_factor_le hk hCK hcstar (ExponentialParameters.varrho_pos Y)
      (by omega : 0 < ExponentialParameters.cellH d Y)
      (hlength (S.ordered.get i).1).2.1 (hlength (S.ordered.get i).1).2.2 hf'
    rw [hθ]
    exact hh

#print axioms actualAtomChain_of_paperParameters

end ExponentialData
end LambertDigits.Resonance.Geometry.Converse
