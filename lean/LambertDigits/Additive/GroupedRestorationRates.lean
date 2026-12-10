import LambertDigits.Additive.GroupedSourceMeans
import LambertDigits.Additive.GroupedPatternRates
import LambertDigits.Additive.Model.TameExceptionRates
import LambertDigits.Arithmetic.Model.ModelAssumptions

/-! # All-scale disappearance of the actual grouped source-restoration cost -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.GroupedTame
open PaperParameter PaperArray TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the true
group deletion cost is exactly the original deletion cost times the visible
original interior/group ratio. -/
theorem groupDeletionMassEq (F : Finset ℕ) (C : ℕ) {Y η : ℝ}
    (hη : 0<η) (hη1 : η ≤ 1) (hx : TameParameters.x0 C Y<ell Y)
    (hb : 0<patternBlocks F (TameParameters.x0 C Y) (ell Y)) :
    groupDeletionMass F C Y η=
      (((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
        patternBlocks F (TameParameters.x0 C Y) (ell Y))*deletionMass C Y η := by
  have hM : ((words Y η).card : ℝ)≠0 := by
    exact_mod_cast (card_pos.mpr (dilations_nonempty (D_pos Y) hη hη1)).ne'
  have hl : ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)≠0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hx).ne'
  have hbR : (patternBlocks F (TameParameters.x0 C Y) (ell Y) : ℝ)≠0 := by
    exact_mod_cast hb.ne'
  simp only [groupDeletionMass,cellCount,groupedCellCount,TameModel.deletionMass,TameParameters.J,M,
    Nat.cast_mul]
  field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the actual
group-normalized deleted-incidence mean vanishes at every real scale. -/
theorem groupDeletionMassTendsto (F : Finset ℕ) (C : ℕ) {η : ℝ}
    (hη : 0<η) (hhalf : η ≤ 1/2) :
    Tendsto (fun Y : ℝ=>groupDeletionMass F C Y η) atTop (𝓝 0) := by
  have hlim := (interiorOverBlocksTendsto F C).mul (deletionMass_tendsto C η hη hhalf)
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [blocksPositiveEventually F C] with Y hb
  have hx : TameParameters.x0 C Y<ell Y := by
    have hh := (blockRemainderBounds F (TameParameters.x0 C Y) (ell Y) hb).1
    have hp := Nat.mul_pos (patternSpanPositive F) hb
    omega
  exact (groupDeletionMassEq F C hη (by linarith) hx hb).symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), genuine
grouped source restoration has a vanishing total cost, uniform in the choice
of the actual full coupling and with no correlation input. -/
theorem fieldVoidLeInnerEventually (F : Finset ℕ) {f : ℕ→ℕ} (hf : Class f)
    (C : ℕ) {η : ℝ} (hη : 0<η) (hhalf : η ≤ 1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠY : ℝ in atTop,
      ∀K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a,
      (field F f C Y η (goodClass C Y) K).empty ≤ innerVoidSampleMean F f C Y η+ε := by
  have hthird : 0<ε/3 := by positivity
  obtain ⟨Yk,_,hk⟩ := coupling_error_threshold (ε/3) hthird
  obtain ⟨Ye,_,he⟩ := exception_threshold C (ε/3) hthird
  have hd := (groupDeletionMassTendsto F C hη hhalf).eventually
    (ge_mem_nhds hthird)
  filter_upwards [eventually_ge_atTop Yk,eventually_ge_atTop Ye,hd,
    lambda_tendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper] with Y hYk hYe hdel hlam hnu hPU
  intro K
  have hdsq : D Y ≤ D Y^2 := by nlinarith [D_pos Y]
  have hdQ : ∀d∈words Y η,d∣Q Y := by
    intro d hd
    exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hd) ((dilations_le hd).trans hdsq)
  have hdP : ∀d∈words Y η,d ≤ P Y := by
    intro d hd
    exact (dilations_le hd).trans (hdsq.trans (D_sq_le_P hlam hnu))
  have hcover : ∀d∈words Y η,∀p : ℕ,p.Prime→p ≤ P Y→p∣Q Y/d := by
    intro d hd p hp hP
    exact prime_dvd_Q_div hlam hnu (dilations_pos hd) (dilations_le hd)
      (Nat.mem_primesLE.mpr ⟨hP,hp⟩)
  have hfinite := fieldVoidLeInner F hf C Y η K hdQ hdP hcover hPU
  have hkY := hk Y hYk
  have heY := he Y hYe
  linarith

#print axioms fieldVoidLeInnerEventually
end LambertDigits.Additive.GroupedTame
