import LambertDigits.Pisot.Rates.ExplicitAtomChains
import LambertDigits.Pisot.Rates.ExplicitAtomGeometry
import LambertDigits.Pisot.Rates.CubeAtomMass
import LambertDigits.Rates.Pisot.Arithmetic.TorusSelection

/-! Finite signed atom selection at a completely displayed mass threshold. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Normality.Divergence.Pisot LambertDigits.Rates.Arithmetic LambertDigits.Rates.Pisot.Arithmetic
open scoped Classical Topology
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {a : ℕ} {d : MStarDataDiv a} (C : ModelData d)
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
variable {v : Fin q → ℝ} {J : ℕ} {hJ : 0 < J}
variable (G : CubeExchangeGeometry A β v J hJ)

/-- `thm:rate-pisot`: the selected chain under explicit numerical tests.
-/
theorem cubeAtomChain_at {angle : ℝ}
    {padding bottom : ℝ} (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (hparam : HasOptimizedSignedParameters C padding)
    (hβ : 0 < β) (hangle : 0 < angle) (hlog : log (a : ℝ) * angle = log β)
    (κ c₀ cstar : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀) (hcstar : 0 < cstar)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |angle - (p : ℝ) / q|)
    (hθ : ∀ Y, C.theta Y = atomTheta d κ
      (paperAtomConstant angle κ cstar) Y)
    (Y : ℕ) (hH : 8 ≤ cellH d Y) (hL : (L0 d bottom Y:ℝ) ≤ (cellH d Y:ℝ)/8)
    (hJread : (multiplicativeLPrime d padding Y:ℝ) ≤ 128*(cellH d Y:ℝ)^4)
    (htarget : (G.width/|(d.coeff 1:ℝ)|)*
      ((cellH d Y:ℝ)^(1/(2*κ))*(a:ℝ)^(-(cellH d Y:ℝ))) ≤ 1)
    (hreserve : 128*((cellH d Y:ℝ)^(4+1/(2*κ))*(a:ℝ)^(-(1/2:ℝ)*cellH d Y)) ≤ 1)
    (hlower : 4*(a:ℝ)^(-(L0 d bottom Y:ℝ)) ≤ log a*(1/angle+1)^(-1/(2*κ)))
    (hgapSmall : 5*(a:ℝ)^(-(cellH d Y:ℝ)) < G.gap/|(d.coeff 1:ℝ)|)
    (hwindow : angle*((LambertDigits.Rates.explicitMantissaThreshold κ c₀:ℝ)+3) ≤ (cellH d Y:ℝ)) :
    ∀ s : ℕ, ∀ w : C.Remainder Y s, ∀ vbar : ℤ, ∀ x : C.Source Y,
      Nonempty (ExplicitAtoms.ActualCubeAtomChain C G Y s w angle hangle vbar (L0 d bottom Y)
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
  let T := LambertDigits.Rates.explicitMantissaThreshold κ c₀
  have hnormalized := atomNormalizedMajorant_le_at d bottom κ CT hCT.le
    (multiplicativeLPrime d padding Y) Y htarget hreserve hH hL hJread
  have hwidth := real_paper_width_at d bottom κ CT CK hκ hCT.le hCK hβ hlog
    (multiplicativeLPrime d padding Y) Y hlower hnormalized (by omega)
  have hzero := atomNormalizedMajorant_le_at d bottom κ 0 (by norm_num)
    (multiplicativeLPrime d padding Y) Y (by simp) hreserve hH hL hJread
  have hgap := real_paper_gap_at d bottom κ gap hκ
    (multiplicativeLPrime d padding Y) Y hgapSmall hzero hL hH
  have hlarge : ∀ vbar k:ℤ, T+1 ≤ cellWindowLength angle (mu d Y) vbar (cellH d Y) k := by
    intro vbar k
    have hh := (cellWindowLength_bounds hangle (mu d Y) vbar (cellH d Y) k).1
    have hd : (T:ℝ)+3 ≤ (cellH d Y:ℝ)/angle :=
      (le_div_iff₀ hangle).mpr (by nlinarith only [hwindow])
    exact_mod_cast (show (T:ℝ)+1 ≤ cellWindowLength angle (mu d Y) vbar (cellH d Y) k by linarith)
  intro s w vbar x
  let L0 := L0 d bottom Y
  let k := atomK d bottom κ Y
  let τ : ℝ := cstar * varrho d Y * cellH d Y
  let S := C.actualCardSelection Y s w angle vbar L0 k τ x
  have hH0 : 0 < poissonCellHeight (C.mean Y) := by
    rw [mean_eq_optimizedSigned C hparam]
    exact lt_of_lt_of_le (by decide : 0 < 8) hH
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

/-- `thm:rate-pisot`: all actual selected chains above the displayed mass threshold.
-/
theorem cubeAtomChain_of_mass {angle : ℝ}
    {padding bottom : ℝ} (hpadding : 0 ≤ padding) (hbottom : 0 < bottom)
    (hparam : HasOptimizedSignedParameters C padding)
    (hβ : 0 < β) (hangle : 0 < angle) (hlog : log (a:ℝ)*angle = log β)
    (κ c₀ cstar : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀) (hcstar : 0 < cstar)
    (htype : ∀ p:ℤ, ∀ q:ℕ, 1 ≤ q → c₀*(q:ℝ)^(-κ) ≤ |angle-(p:ℝ)/q|)
    (hθ : ∀ Y, C.theta Y = atomTheta d κ (paperAtomConstant angle κ cstar) Y)
    (Y : ℕ)
    (hmass : cubeAtomMassThreshold d padding bottom angle κ c₀
      (G.width/|(d.coeff 1:ℝ)|) (G.gap/|(d.coeff 1:ℝ)|) ≤ lambda d Y) :
    ∀ s:ℕ, ∀ w:C.Remainder Y s, ∀ vbar:ℤ, ∀ x:C.Source Y,
      Nonempty (ExplicitAtoms.ActualCubeAtomChain C G Y s w angle hangle vbar
        (L0 d bottom Y) (atomK d bottom κ Y) (cstar*varrho d Y*cellH d Y) x
        κ c₀ (by exact_mod_cast (show 1<a by have := d.two_le_a; omega)) hk hc₀ htype) := by
  let CT : ℝ := G.width/|(d.coeff 1:ℝ)|
  let gap : ℝ := G.gap/|(d.coeff 1:ℝ)|
  have hCT : 0 < CT := div_pos G.width_pos (abs_pos.mpr (exceptional_constant_ne_zero d))
  have hg : 0 < gap := div_pos G.gap_pos (abs_pos.mpr (exceptional_constant_ne_zero d))
  have hh := cube_height_requirement d padding bottom angle κ c₀ CT gap Y hmass
  have hHreal : (8:ℝ) ≤ cellH d Y := (le_max_left _ _).trans hh
  have hH : 8 ≤ cellH d Y := by exact_mod_cast hHreal
  have htarget : 2*CT*(log (a:ℝ))^(-(2:ℝ)) ≤ (cellH d Y:ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have hgap : log (10/gap)/log (a:ℝ) ≤ (cellH d Y:ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hh))
  have hold := cube_mass_old d padding bottom angle κ c₀ CT gap Y hmass
  have hhold := LambertDigits.Rates.Effective.atom_height_requirement d 2 (max 1 bottom) κ c₀ Y hold
  have hr : 128*720*(log 2/2)^(-(6:ℝ)) ≤ (cellH d Y:ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hhold))
  exact cubeAtomChain_at C G hpadding hbottom hparam hβ hangle hlog κ c₀ cstar hk hc₀ hcstar
    htype hθ Y hH (cube_bottom_upper d padding bottom angle κ c₀ CT gap Y hmass)
    (cube_read_length_test d hpadding bottom angle κ c₀ CT gap Y hmass)
    (cube_target_test d hk hCT.le Y (by omega) htarget)
    (LambertDigits.Rates.Effective.atom_reserve_test d hk Y (by omega) hr)
    (cube_bottom_lower d padding hbottom hangle κ c₀ CT gap Y hmass)
    (cube_gap_test d hg Y hgap)
    (cube_window_test d padding bottom hangle κ c₀ CT gap Y hmass)

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.cubeAtomChain_at
#print axioms LambertDigits.Pisot.Rates.cubeAtomChain_of_mass
