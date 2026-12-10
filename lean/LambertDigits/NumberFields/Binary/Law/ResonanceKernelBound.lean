import LambertDigits.NumberFields.Binary.Law.ResonanceKernelNormalization

/-! # Uniformly vanishing actual collision-kernel errors -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped Topology BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def degree (C : ℕ) (Y : ℝ) : ℕ := 2 * (d.initialExponent + C * smallBudget Y) + 1

def degreeFactor (C : ℕ) : ℕ := 2 * d.initialExponent + C + 1

/-- Only the concrete pre-read budget is needed, so the result applies to
the unmarked field, a class filter, and all finite marks simultaneously. -/
theorem kernel_bounds_eventually (C : ℕ) (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (S : Type) [Fintype S] (J k' : ℕ) (F : ReadField S J k'),
      F.Kbar ≤ 2 * LambertDigits.Additive.Model.TameModel.k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) →
      F.Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η ≤ normBudget A η Y ∧
      (degree d C Y : ℝ) * F.Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
        normCodegreeBudget ((degreeFactor d C : ℝ) * A) η Y ∧
      F.s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
          (DataSourceModel.eta d Y) / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
        2 * Real.sqrt (DataSourceModel.eta d Y) +
          3 * m1 Y * normBudget A η Y /
            Real.log (1 / DataSourceModel.eta d Y) := by
  obtain ⟨A, hA, hdichte⟩ := LambertDigits.Arithmetic.Model.divisor_density_lemma_a5
  let W : ℝ := DataSourceModel.bound d + 1
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨W * A, mul_pos hW hA, ?_⟩
  have hη1 : η ≤ 1 := by linarith
  filter_upwards [D_tendsto.eventually_ge_atTop 3,
    LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    (tendsto_order.mp (LambertDigits.Additive.Model.TameParameters.normalization_tendsto C)).2 2 (by norm_num),
    nu_tendsto.eventually_ge_atTop 16,
    DataSourceModel.eventually_log_eta_lower d]
      with Y hD hm hratio hν hlog
  intro S inst J k' F hbudget
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη hη1 hm
  have hI : (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) /
      LambertDigits.Additive.Model.TameParameters.J C Y η ≤ 2 := by
    rw [LambertDigits.Additive.Model.TameParameters.normalization_eq C Y η hη hη1 hm]
    exact hratio.le
  have hk := candidates_div_j_le C Y η hη hη1 hm hratio.le
  have hlogW : Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) ≤ W * Real.log (w Y + 1) := by
    apply (WeightedSourceModel.log_cap_le (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y).trans
    apply mul_le_mul_of_nonneg_right _ (log_w_nonneg Y)
    dsimp [W, DataSourceModel.bound]
    linarith
  have hbW : F.Kbar ≤ 2 * LambertDigits.Additive.Model.TameModel.k C Y * divisorDensity (D Y) * W * Real.log (w Y + 1) := by
    apply hbudget.trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hlogW
      (show 0 ≤ 2 * (LambertDigits.Additive.Model.TameModel.k C Y : ℝ) * divisorDensity (D Y) from
        mul_nonneg (by positivity) (divisor_density_nonneg (D Y)))
  have hK := KernelNormalization.budget_denominator F hA.le hW.le hη hJ hk (hdichte (D Y) hD) hbW
  have hK0 : 0 ≤ F.Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η :=
    div_nonneg F.Kbar_nonneg hJ.le
  have hdeg := LambertDigits.NumberFields.Galois.KernelNormalization.degree_bound d.initialExponent C Y
  have hprod := mul_le_mul hdeg hK hK0
    (by unfold B1; positivity : 0 ≤ (degreeFactor d C : ℝ) * (2 * B1 Y + 1))
  have hcK : (degree d C Y : ℝ) * F.Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η ≤
      normCodegreeBudget ((degreeFactor d C : ℝ) * (W * A)) η Y := by
    calc
      _ = (degree d C Y : ℝ) * (F.Kbar / LambertDigits.Additive.Model.TameParameters.J C Y η) := by ring
      _ ≤ ((degreeFactor d C : ℝ) * (2 * B1 Y + 1)) * normBudget (W * A) η Y := hprod
      _ = _ := by unfold normCodegreeBudget normBudget; ring
  have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
  exact ⟨hK, hcK, LambertDigits.NumberFields.Galois.KernelNormalization.S2_denominator F _ _ hJ.le hK (Nat.floor_le hm1)
    hm1 hI (by linarith)⟩

/-- The error of the actual collision contract, at its original volume J₀,
is eventually smaller than any prescribed positive number. -/
theorem kernel_errors_eventually (C : ℕ) (η B : ℝ)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (S : Type) [Fintype S] (J k' : ℕ) (F : ReadField S J k'),
      F.Kbar ≤ 2 * LambertDigits.Additive.Model.TameModel.k C Y * divisorDensity (D Y) * Real.log (WeightedSourceModel.cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y + 1) →
      (F.s2Star (LambertDigits.Additive.Model.TameParameters.I C Y η) (mStar Y)
        (DataSourceModel.eta d Y) +
        2 * ((degree d C Y : ℝ) * F.Kbar +
          2 * Real.sqrt ((degree d C Y : ℝ) * B * LambertDigits.Additive.Model.TameParameters.I C Y η * F.Kbar))) /
        LambertDigits.Additive.Model.TameParameters.J C Y η ≤ ε := by
  obtain ⟨A, hA, hbound⟩ := kernel_bounds_eventually d C η hη hηhalf
  let χ := normCodegreeBudget ((degreeFactor d C : ℝ) * A) η
  have hχ := norm_codegree_budget_tendsto ((degreeFactor d C : ℝ) * A) η
  have hpenalty : Tendsto (fun Y => 2 * χ Y + 4 * Real.sqrt (2 * B * χ Y)) atTop (𝓝 0) := by
    have hh := (hχ.const_mul 2).add
      ((Real.continuous_sqrt.continuousAt.tendsto.comp (hχ.const_mul (2 * B))).const_mul 4)
    simpa only [mul_zero, Real.sqrt_zero, add_zero, Function.comp_apply] using hh
  have hS := DataSourceModel.S2_majorant_tendsto d A η
  have hrate := (hS.add hpenalty).eventually (ge_mem_nhds (by simpa using hε))
  filter_upwards [hbound, hrate, LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    (LambertDigits.Additive.Model.TameParameters.I_div_J_tendsto C hη (by linarith)).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))] with Y hb hrate hm hI
  intro S inst J k' F hbudget
  obtain ⟨hK, hcK, hS2⟩ := hb S J k' F hbudget
  have hJ : (0 : ℝ) < LambertDigits.Additive.Model.TameParameters.J C Y η := by
    exact_mod_cast LambertDigits.Additive.Model.TameParameters.J_pos C Y hη (by linarith) hm
  have hχ0 : 0 ≤ χ Y := norm_codegree_budget_nonneg (by positivity) hη Y
  have hpen := LambertDigits.NumberFields.Galois.KernelNormalization.collision_penalty F _ _ hJ hB hχ0 hI hcK
  rw [add_div]
  exact (add_le_add hS2 hpen).trans hrate

#print axioms kernel_bounds_eventually
#print axioms kernel_errors_eventually
end LambertDigits.NumberFields.Binary.Law.PartiallyActiveField
