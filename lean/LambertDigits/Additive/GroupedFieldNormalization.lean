import LambertDigits.Additive.GroupedIntensity
import LambertDigits.Additive.GroupedPatternRates
import LambertDigits.Additive.NonlinearFieldNormalization

/-! # Exact normalization of the genuine grouped tame field -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), each
positive complete grouping has a positive common actual target count. -/
theorem cellCountPositive (F : Finset ℕ) (C : ℕ) {Y η : ℝ}
    (hη : 0<η) (hη1 : η≤1)
    (hb : 0<patternBlocks F (TameParameters.x0 C Y) (ell Y)) :
    0<cellCount F C Y η := Nat.mul_pos (M_pos Y hη hη1) hb

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original word count cancels exactly in the grouped incidence ratio. -/
theorem incidenceRatioEq (F : Finset ℕ) (C : ℕ) {Y η : ℝ}
    (hη : 0<η) (hη1 : η≤1) :
    (TameParameters.I C Y η : ℝ)/cellCount F C Y η=
      (TameParameters.LPrime C Y : ℝ)/patternBlocks F (TameParameters.x0 C Y) (ell Y) := by
  have hM : (M Y η : ℝ)≠0 := by exact_mod_cast (M_pos Y hη hη1).ne'
  change ((M Y η*TameParameters.LPrime C Y : ℕ) : ℝ)/
    ((M Y η*patternBlocks F (TameParameters.x0 C Y) (ell Y) : ℕ) : ℝ)=_
  push_cast
  exact mul_div_mul_left _ _ hM

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
original and new genuine cell counts have precisely the interior/block ratio. -/
theorem oldCellRatioEq (F : Finset ℕ) (C : ℕ) {Y η : ℝ}
    (hη : 0<η) (hη1 : η≤1) :
    (TameParameters.J C Y η : ℝ)/cellCount F C Y η=
      ((ell Y-TameParameters.x0 C Y : ℕ) : ℝ)/
        patternBlocks F (TameParameters.x0 C Y) (ell Y) := by
  have hM : (M Y η : ℝ)≠0 := by exact_mod_cast (M_pos Y hη hη1).ne'
  change ((M Y η*(ell Y-TameParameters.x0 C Y) : ℕ) : ℝ)/
    ((M Y η*patternBlocks F (TameParameters.x0 C Y) (ell Y) : ℕ) : ℝ)=_
  push_cast
  exact mul_div_mul_left _ _ hM

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual read/group ratio tends to the fixed span on every real scale. -/
theorem incidenceRatioTendsto (F : Finset ℕ) (C : ℕ) {η : ℝ}
    (hη : 0<η) (hη1 : η≤1) :
    Tendsto (fun Y : ℝ => (TameParameters.I C Y η : ℝ)/cellCount F C Y η)
      atTop (𝓝 (patternSpan F : ℝ)) := by
  have h := (TameParameters.normalization_tendsto C).mul (interiorOverBlocksTendsto F C)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [TameParameters.eventually_x0_lt_ell C] with Y hx
  have hE : (((ell Y-TameParameters.x0 C Y : ℕ) : ℝ))≠0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hx).ne'
  rw [incidenceRatioEq F C hη hη1]
  exact div_mul_div_cancel₀ hE

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
independently averaged genuine field intensity is eventually at most the
literal pattern cardinality plus any prescribed error. -/
theorem fieldIntensityUpperEventually (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ)
    {η ε : ℝ} (hη : 0<η) (hη1 : η≤1) (hε : 0<ε) :
    ∀ᶠY : ℝ in atTop,∀good,∀K,
      (field F f C Y η good K).b≤(F.card : ℝ)+ε := by
  have hM : (patternSpan F : ℝ)≠0 := by exact_mod_cast (patternSpanPositive F).ne'
  have h := ((incidenceRatioTendsto F C hη hη1).const_mul (F.card : ℝ)).div_const
    (patternSpan F : ℝ)
  have hh : (F.card : ℝ)*(patternSpan F : ℝ)/(patternSpan F : ℝ)=(F.card : ℝ) := by field_simp
  rw [hh] at h
  filter_upwards [h.eventually (ge_mem_nhds (by linarith : (F.card : ℝ)<F.card+ε))]
    with Y hY good K
  exact (fieldIntensityLe F f C Y η good K).trans (by convert hY using 1 <;> ring)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
unchanged candidate range costs only a fixed span multiple per actual group. -/
theorem offsetsPerCellEventually (F : Finset ℕ) (C : ℕ) {η : ℝ}
    (hη : 0<η) (hη1 : η≤1) :
    ∀ᶠY : ℝ in atTop,(k C Y : ℝ)/cellCount F C Y η≤12*(patternSpan F : ℝ)/η := by
  have hspan : (0 : ℝ)<patternSpan F := by exact_mod_cast patternSpanPositive F
  filter_upwards [TameParameters.eventually_x0_lt_ell C,
    (TameParameters.normalization_tendsto C).eventually (ge_mem_nhds (by norm_num : (1 : ℝ)<2)),
    (interiorOverBlocksTendsto F C).eventually
      (ge_mem_nhds (by linarith : (patternSpan F : ℝ)<2*patternSpan F))]
    with Y hx hL hB
  have hJ : (TameParameters.J C Y η : ℝ)≠0 := by
    exact_mod_cast (TameParameters.J_pos C Y hη hη1 hx).ne'
  have hk := candidates_div_j_le C Y η hη hη1 hx hL
  have hj : (TameParameters.J C Y η : ℝ)/cellCount F C Y η≤2*(patternSpan F : ℝ) := by
    rw [oldCellRatioEq F C hη hη1]
    exact hB
  calc
    _ = ((k C Y : ℝ)/TameParameters.J C Y η)*
        ((TameParameters.J C Y η : ℝ)/cellCount F C Y η) :=
      (div_mul_div_cancel₀ hJ).symm
    _ ≤ (6/η)*(2*(patternSpan F : ℝ)) :=
      mul_le_mul hk hj (by positivity) (by positivity)
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual unchanged dependent-rest KL budget, divided by actual group count,
has the original vanishing logarithmic majorant. -/
theorem fieldNormalizedBudgetEventually (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ)
    {η : ℝ} (hη : 0<η) (hηhalf : η≤1/2) :
    ∃A : ℝ,0<A ∧ ∀ᶠY : ℝ in atTop,∀good,∀K,
      (field F f C Y η good K).Kbar/cellCount F C Y η≤
        A*rhoMajorant Y*Real.log ((w Y : ℝ)+1) := by
  obtain ⟨A,hA,hden⟩ := Nonlinear.divisorDensityBound
  obtain ⟨Yd,hYd⟩ := dvd_q_threshold
  have hη1 : η≤1 := by linarith
  have hspan : (0 : ℝ)<patternSpan F := by exact_mod_cast patternSpanPositive F
  refine ⟨24*A*(patternSpan F : ℝ)/η,by positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop Yd,offsetsPerCellEventually F C hη hη1]
    with Y hd hY hk good K
  have hdQ : ∀d : ℕ,0<d → d≤D Y → d∣Q Y := by
    intro d hd hdD
    exact hYd Y hY d hd (hdD.trans (by nlinarith [D_pos Y]))
  have hb := fieldBudget F f C Y η hηhalf hdQ good K
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*(k C Y : ℝ))) (log_w_nonneg Y)
  have hcoef : 0≤2*A*rhoMajorant Y*Real.log ((w Y : ℝ)+1) :=
    mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  calc
    _ ≤ (2*(k C Y : ℝ)*(A*rhoMajorant Y)*Real.log ((w Y : ℝ)+1))/cellCount F C Y η :=
      div_le_div_of_nonneg_right (hb.trans hstep) (Nat.cast_nonneg _)
    _ = ((k C Y : ℝ)/cellCount F C Y η)*(2*A*rhoMajorant Y*Real.log ((w Y : ℝ)+1)) := by ring
    _ ≤ (12*(patternSpan F : ℝ)/η)*(2*A*rhoMajorant Y*Real.log ((w Y : ℝ)+1)) :=
      mul_le_mul_of_nonneg_right hk hcoef
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
integer grouped co-degree is bounded by the original linear scale.
-/
theorem coDegreeLePaper (F : Finset ℕ) (C : ℕ) (Y : ℝ) :
    (coDegree F C Y : ℝ)≤((C : ℝ)+2*((F.sup id : ℕ) : ℝ)+1)*(2*B1 Y+1) := by
  have hB : 0≤B1 Y := sq_nonneg _
  have hf : (smallBudget Y : ℝ)≤B1 Y := Nat.floor_le hB
  have hm := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg C : (0 : ℝ)≤C)
  simp only [coDegree,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ)≤2*((F.sup id : ℕ) : ℝ)+1) hB]

end LambertDigits.Additive.GroupedTame
