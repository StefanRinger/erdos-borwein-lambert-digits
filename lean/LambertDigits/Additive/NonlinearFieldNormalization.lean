import LambertDigits.Additive.NonlinearField
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-! # Exact nonlinear cell, incidence and actual KL normalization -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Topology Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
positive literal nonlinear interior has a positive original cell count. -/
theorem cellCountPositive {alpha η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : margin alpha Y < wordLength alpha Y) : 0 < cellCount alpha η Y := by
  exact Nat.mul_pos (card_pos.mpr
    (dilations_nonempty (PaperParameter.D_pos Y) hη hη1)) (Nat.sub_pos_of_lt hx)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
new candidate count costs at most 6/eta per original cell. -/
theorem offsetsPerCellLe {alpha η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hx : margin alpha Y < wordLength alpha Y)
    (hL : readLength alpha Y ≤ 2*(wordLength alpha Y-margin alpha Y)) :
    ((offsets alpha Y).card : ℝ)/cellCount alpha η Y ≤ 6/η := by
  have hD : 1 ≤ PaperParameter.D Y := PaperParameter.D_pos Y
  have hread : 1 ≤ readLength alpha Y := by unfold readLength; omega
  have hk : (offsets alpha Y).card ≤ 3*PaperParameter.D Y*readLength alpha Y := by
    have hmul := Nat.mul_le_mul_left (PaperParameter.D Y) hread
    rw [offsetsCard]
    nlinarith
  have hk' : (offsets alpha Y).card ≤
      6*PaperParameter.D Y*(wordLength alpha Y-margin alpha Y) := by
    exact hk.trans (by nlinarith [Nat.mul_le_mul_left (3*PaperParameter.D Y) hL])
  have hcard := (card_dilations_bounds (PaperParameter.D Y) hη.le hη1).1
  have hcard' := mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg (wordLength alpha Y-margin alpha Y) : (0 : ℝ) ≤ _)
  have hcount : η*(PaperParameter.D Y : ℝ)*(wordLength alpha Y-margin alpha Y : ℕ) ≤
      (cellCount alpha η Y : ℝ) := by
    simpa only [cellCount,words,Nat.cast_mul] using hcard'
  have hkR : ((offsets alpha Y).card : ℝ) ≤
      6*(PaperParameter.D Y : ℝ)*(wordLength alpha Y-margin alpha Y : ℕ) := by
    exact_mod_cast hk'
  have hscaled := mul_le_mul_of_nonneg_right hkR hη.le
  have hJ : (0 : ℝ) < cellCount alpha η Y := by exact_mod_cast cellCountPositive hη hη1 hx
  apply (div_le_iff₀ hJ).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hη).mpr
  nlinarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
original incidence/cell ratio is the true read/interior ratio. -/
theorem incidenceRatioEq {alpha η Y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (incidenceCount alpha η Y : ℝ)/cellCount alpha η Y =
      (readLength alpha Y : ℝ)/(wordLength alpha Y-margin alpha Y : ℕ) := by
  have hM : ((words η Y).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (dilations_nonempty (PaperParameter.D_pos Y) hη hη1)).ne'
  simp only [incidenceCount,cellCount,Nat.cast_mul]
  exact mul_div_mul_left _ _ hM

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
nonlinear geometry is asymptotically of intensity at most one on all scales. -/
theorem incidenceRatioTendsto {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y : ℝ => (incidenceCount alpha η Y : ℝ)/cellCount alpha η Y) atTop (𝓝 1) := by
  apply (readLengthRatio ha ha3).congr
  intro Y
  exact (incidenceRatioEq hη hη1).symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
field's upper intensity follows from its real incidence geometry alone. -/
theorem fieldIntensityUpperEventually {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : Couplings alpha Y, (field alpha η Y K).b ≤ 1+ε := by
  filter_upwards [(incidenceRatioTendsto ha ha3 hη (by linarith)).eventually
      (ge_mem_nhds (by linarith : (1 : ℝ)<1+ε)),
    scaleTendsto.eventually_ge_atTop 1,PaperParameter.nu_tendsto.eventually_ge_atTop 1]
    with Y hr hl hn K
  exact (ReadField.b_le_incidences (fieldGeometryAtScale alpha hηhalf hl hn K)).trans hr

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the proved
original divisor density supplies a single genuine all-scale KL constant. -/
theorem divisorDensityBound : ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
    divisorDensity (PaperParameter.D Y) ≤ A*PaperParameter.rhoMajorant Y := by
  obtain ⟨A,hA,hbound⟩ := divisor_density_lemma_a5
  refine ⟨A,hA,?_⟩
  filter_upwards [PaperParameter.D_tendsto.eventually_ge_atTop 3] with Y hD
  exact hbound (PaperParameter.D Y) hD

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear dependent-rest entropy is normalized by its original target cells. -/
theorem fieldNormalizedBudgetAtScale {alpha η Y A : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1/2)
    (hA : 0 ≤ A) (hlam : 1 ≤ scale Y) (hnu : 1 ≤ PaperParameter.nu Y)
    (hx : margin alpha Y < wordLength alpha Y)
    (hL : readLength alpha Y ≤ 2*(wordLength alpha Y-margin alpha Y))
    (hdensity : divisorDensity (PaperParameter.D Y) ≤ A*PaperParameter.rhoMajorant Y)
    (K : Couplings alpha Y) :
    (field alpha η Y K).Kbar/cellCount alpha η Y ≤
      (12*A/η)*PaperParameter.rhoMajorant Y*Real.log ((PaperParameter.w Y : ℝ)+1) := by
  have hη1 : η ≤ 1 := by linarith
  have hJ : (0 : ℝ) < cellCount alpha η Y := by exact_mod_cast cellCountPositive hη hη1 hx
  have hk := offsetsPerCellLe hη hη1 hx hL
  have hb := fieldBudgetAtScale alpha hηhalf hlam hnu K
  have hlog := PaperParameter.log_w_nonneg Y
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ 2*((offsets alpha Y).card : ℝ))) hlog
  have hcoef : 0 ≤ 2*A*PaperParameter.rhoMajorant Y*Real.log ((PaperParameter.w Y : ℝ)+1) :=
    mul_nonneg (mul_nonneg (by positivity) (PaperParameter.rho_majorant_nonneg Y)) hlog
  calc
    _ ≤ (2*((offsets alpha Y).card : ℝ)*(A*PaperParameter.rhoMajorant Y)*
        Real.log ((PaperParameter.w Y : ℝ)+1))/cellCount alpha η Y :=
      div_le_div_of_nonneg_right (hb.trans hstep) hJ.le
    _ = (((offsets alpha Y).card : ℝ)/cellCount alpha η Y)*
        (2*A*PaperParameter.rhoMajorant Y*Real.log ((PaperParameter.w Y : ℝ)+1)) := by ring
    _ ≤ (6/η)*(2*A*PaperParameter.rhoMajorant Y*Real.log ((PaperParameter.w Y : ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hk hcoef
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the complete
actual normalized KL budget holds on all large real scales with no contract. -/
theorem fieldNormalizedBudgetEventually {alpha η : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (hη : 0 < η) (hηhalf : η ≤ 1/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ K : Couplings alpha Y,
      (field alpha η Y K).Kbar/cellCount alpha η Y ≤
        A*PaperParameter.rhoMajorant Y*Real.log ((PaperParameter.w Y : ℝ)+1) := by
  obtain ⟨A,hA,hd⟩ := divisorDensityBound
  refine ⟨12*A/η,by positivity,?_⟩
  filter_upwards [hd,scaleTendsto.eventually_ge_atTop 1,
    PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    marginLtWordLengthEventually ha ha3,readLengthLeTwiceInteriorEventually ha ha3]
    with Y hden hlam hnu hx hL K
  exact fieldNormalizedBudgetAtScale hη hηhalf hA.le hlam hnu hx hL hden K

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
integer cutoffs satisfy the real original m1 and squared bounds.
-/
theorem fieldCutoffBounds {Y : ℝ} (hnu : 0 ≤ PaperParameter.nu Y) :
    (PaperArray.mStar Y : ℝ) ≤ PaperParameter.m1 Y ∧
      (((PaperArray.smallBudget Y+1)^2 : ℕ) : ℝ) ≤ (PaperParameter.B1 Y+1)^2 := by
  constructor
  · exact Nat.floor_le (Real.rpow_nonneg hnu _)
  · have hb : (PaperArray.smallBudget Y : ℝ) ≤ PaperParameter.B1 Y :=
      Nat.floor_le (sq_nonneg _)
    push_cast
    nlinarith [sq_nonneg (PaperParameter.B1 Y-(PaperArray.smallBudget Y : ℝ))]

end LambertDigits.Additive.Nonlinear
