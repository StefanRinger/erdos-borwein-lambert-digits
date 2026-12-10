import LambertDigits.Rates.Pisot.Arithmetic.TorusNumerics
import LambertDigits.Rates.Pisot.Arithmetic.ArithmeticData
import LambertDigits.Rates.ArithmeticWindows
import LambertDigits.Normality.Divergence.Pisot.TorusSelection

/-! Concrete cube atom chains for the optimized actual signed carrier. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Pisot LambertDigits.Rates.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Rates.Pisot.Arithmetic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
variable {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
variable (G : CubeExchangeGeometry A β v J hJ)

theorem mean_eq_optimizedSigned {padding : ℝ}
    (h : HasOptimizedSignedParameters C padding) (Y : ℕ) : C.mean Y = mu d Y := by
  simp only [ModelData.mean, ModelData.primes, mu, primes, h.w_eq, h.z_eq]

/-- The concrete torus chain. -/
theorem actualCubeAtomChain_of_optimizedParameters {angle : ℝ}
    {padding bottom : ℝ} (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (hparam : HasOptimizedSignedParameters C padding)
    (hβ : 0 < β) (hangle : 0 < angle) (hlog : log (a : ℝ) * angle = log β)
    (κ c₀ cstar : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀) (hcstar : 0 < cstar)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |angle - (p : ℝ) / q|)
    (hθ : ∀ Y, C.theta Y = atomTheta d κ
      (paperAtomConstant angle κ cstar) Y) :
    ∀ᶠ Y in atTop, ∀ s : ℕ, ∀ w : C.Remainder Y s, ∀ vbar : ℤ, ∀ x : C.Source Y,
      Nonempty (ActualCubeAtomChain C G Y s w angle hangle vbar (L0 d bottom Y)
        (atomK d bottom κ Y)
        (cstar * varrho d Y * cellH d Y) x
        κ c₀ (by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)) hk hc₀ htype) := by
  have ha : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : 0 < (a : ℝ) := by linarith
  have hκ : 0 < κ := by linarith
  let CT : ℝ := G.width / |(d.coeff 1 : ℝ)|
  have hCT : 0 < CT := div_pos G.width_pos (abs_pos.mpr (exceptional_constant_ne_zero d))
  let gap : ℝ := G.gap / |(d.coeff 1 : ℝ)|
  have hgapPos : 0 < gap := div_pos G.gap_pos (abs_pos.mpr (exceptional_constant_ne_zero d))
  let CK : ℝ := 1 / angle + 1
  have hCK : 0 < CK := by dsimp only [CK]; positivity
  let T := mantissaThreshold ha hk hc₀ htype
  filter_upwards [real_paper_width_eventually d padding hpadding hbottom hβ hlog hκ hCT.le hCK,
    real_paper_gap_eventually d padding hpadding hbottom hκ hgapPos,
    cellWindowLength_large_eventually d hangle (T + 1),
    (cellH_tendsto d).eventually_ge_atTop 1]
    with Y hwidth hgap hlarge hH
  intro s w vbar x
  let L0 := L0 d bottom Y
  let k := atomK d bottom κ Y
  let τ : ℝ := cstar * varrho d Y * cellH d Y
  let S := C.actualCardSelection Y s w angle vbar L0 k τ x
  have hH0 : 0 < poissonCellHeight (C.mean Y) := by
    rw [mean_eq_optimizedSigned C hparam]
    exact lt_of_lt_of_le (by decide : 0 < 1) hH
  have hHeq : poissonCellHeight (C.mean Y) = cellH d Y := by
    rw [mean_eq_optimizedSigned C hparam]
    rfl
  have hlength (c : C.ActualCell Y angle) :
      T ≤ cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 ∧
      0 < cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 ∧
      (cellWindowLength angle (C.mean Y) vbar (poissonCellHeight (C.mean Y)) c.2 : ℝ) ≤
        CK * cellH d Y := by
    have hlarge' : T + 1 ≤ cellWindowLength angle (C.mean Y) vbar
        (poissonCellHeight (C.mean Y)) c.2 := by
      rw [hHeq, mean_eq_optimizedSigned C hparam]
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
          rw [hparam.L_eq, mean_eq_optimizedSigned C hparam]
        _ ≤ _ := hh.1
    · exact hh.2.trans_eq (by rw [hHeq])
  let tail := fun i : Fin S.ordered.length => atomTailAt a κ
    (cellH d Y) L0 (multiplicativeLPrime d padding Y) (S.heightOf (S.ordered.get i))
  let pivotEnvelope := fun i : Fin S.ordered.length =>
    atomRhoMax a L0 * (a : ℝ) ^ S.heightOf (S.ordered.get i)
  have hiota : (G.width / β^C.L Y) / |(d.coeff 1 : ℝ)| =
      CT / β^(ell d Y) := by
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
    exact hgap (S.heightOf (S.ordered.get i)) (hpivot i).2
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
    have hJ : multiplicativeLPrime d padding Y = C.J Y := (congrFun hparam.J_eq Y).symm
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

end LambertDigits.Rates.Pisot.Arithmetic
