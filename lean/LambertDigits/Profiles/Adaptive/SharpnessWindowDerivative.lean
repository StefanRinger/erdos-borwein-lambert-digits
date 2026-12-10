import LambertDigits.Profiles.Adaptive.SharpnessDerivativeRatio
import LambertDigits.Profiles.Adaptive.SharpnessWindowScale

/-! # The actual derivative comparison on every prescribed sub-root window -/
noncomputable section
open Real Set Filter Finset
open scoped Classical Topology ContDiff BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), the Jacobian
logarithm has the required cost on a genuine short x interval.
-/
theorem sharpnessLogRootDistanceBound {x x' r : ℝ}
    (hx : 0 < x) (_hr : 0 ≤ r) (hrsmall : r ≤ x / 2)
    (hd : |x' - x| ≤ r) :
    |log (sqrt x') - log (sqrt x)| ≤ r / x := by
  have hx' : 0 < x' := by
    have h := (abs_le.mp hd).1
    linarith
  have hmin : x / 2 ≤ min x x' := le_min (by linarith) (by
    have h := (abs_le.mp hd).1
    linarith)
  have hder (z : ℝ) (hz : z ∈ Icc (min x x') (max x x')) :
      HasDerivAt (fun y : ℝ => log y / 2) (z⁻¹ / 2) z :=
    (Real.hasDerivAt_log (lt_of_lt_of_le (half_pos hx) (hmin.trans hz.1)).ne').div_const 2
  have hbound (z : ℝ) (hz : z ∈ Icc (min x x') (max x x')) :
      ‖deriv (fun y : ℝ => log y / 2) z‖ ≤ 1 / x := by
    have hzlow : x / 2 ≤ z := hmin.trans hz.1
    have hzpos : 0 < z := (half_pos hx).trans_le hzlow
    rw [(hder z hz).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_eq_one_div]
    calc
      (1 / z) / 2 ≤ (1 / (x / 2)) / 2 :=
        div_le_div_of_nonneg_right (one_div_le_one_div_of_le (half_pos hx) hzlow) (by norm_num)
      _ = 1 / x := by ring
  have h := (convex_Icc (min x x') (max x x')).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hder z hz).differentiableAt) hbound
    (show x ∈ Icc (min x x') (max x x') from ⟨min_le_left _ _, le_max_left _ _⟩)
    (show x' ∈ Icc (min x x') (max x x') from ⟨min_le_right _ _, le_max_right _ _⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [Real.log_sqrt hx'.le, Real.log_sqrt hx.le]
  exact h.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

/-- Paper: rem:profile-window-sharpness (Remark F.34), there are genuine
integer thresholds for the fixed stage templates such that every later
choice of stage endpoints gives the prescribed two-sided derivative
comparison for all sufficiently large x and x'.
-/
theorem sharpnessDerivativeStageThresholds (W : ℝ → ℝ)
    (hWpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hW : Tendsto (fun x : ℝ => W x / sqrt x) atTop (𝓝 0))
    (mass : ℕ → ℕ) (rad : ℕ → ℝ) (hrad : ∀ n, 0 < rad n)
    (hsmall : ∀ n, rad n < 1 / 2) (hmass : ∀ n, 1 / 8 < (mass n : ℝ))
    {G : ℝ} (hG : 1 < G) :
    ∃ thresholds : ℕ → ℕ, (∀ j, 4 ≤ thresholds j) ∧
      ∀ starts : ℕ → ℕ, (∀ j, thresholds j ≤ starts j) →
        ∃ X : ℝ, ∀ x x' : ℝ, X ≤ x → X ≤ x' → |x' - x| ≤ W x →
          let A := sharpnessStageValues starts (fun j => (mass j : ℝ))
          let δ := sharpnessStageValues starts rad
          let hδ := fun n => hrad (sharpnessStageIndex starts n)
          G⁻¹ ≤ deriv (sharpnessRootProfile A δ hδ) x' /
            deriv (sharpnessRootProfile A δ hδ) x ∧
          deriv (sharpnessRootProfile A δ hδ) x' /
            deriv (sharpnessRootProfile A δ hδ) x ≤ G := by
  let L : ℕ → ℝ := sharpnessLogPrefixBound (fun j => (mass j : ℝ)) rad hrad hmass
  have hLp (j : ℕ) : 0 < L j := sharpnessLogPrefixBoundPositive _ _ _ _ j
  have hex (j : ℕ) := sharpnessWindowStageThreshold W hW (4 * L j + 1) (log G)
    (log_pos hG)
  choose thresholds hthresholds hthreshold using hex
  refine ⟨thresholds, hthresholds, ?_⟩
  intro starts hstarts
  have hratio : ∀ᶠ x : ℝ in atTop, W x / sqrt x ≤ 1 / 2 :=
    hW.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hroot : ∀ᶠ x : ℝ in atTop, (starts 0 : ℝ) ≤ 4 * sqrt x :=
    (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop _
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hratio.and hroot))
  refine ⟨X, ?_⟩
  intro x x' hxX _hx'X hd
  obtain ⟨hx1, hr, hs0⟩ := hX x hxX
  have hx : 0 < x := by linarith
  have hsqrt : 0 < sqrt x := sqrt_pos.2 hx
  have hWx : W x ≤ sqrt x / 2 := by
    have h := (div_le_iff₀ hsqrt).mp hr
    linarith
  have hsqrtx : sqrt x ≤ x := (sqrt_le_iff).mpr
    ⟨hx.le, by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]⟩
  have hsmallx : W x ≤ x / 2 := hWx.trans (by linarith)
  have hx' : 0 < x' := by
    have h := (abs_le.mp hd).1
    linarith
  let u : ℝ := 4 * sqrt x
  let v : ℝ := 4 * sqrt x'
  let j : ℕ := sharpnessStageIndex starts ⌊max u v⌋₊
  have hdist : |v - u| ≤ 4 * W x / sqrt x :=
    sharpnessRootDistanceBound hx hx'.le (hWpos x hx).le hd
  have hdist2 : |v - u| ≤ 2 := hdist.trans (by
    have h := (div_le_iff₀ hsqrt).mp hr
    apply (div_le_iff₀ hsqrt).mpr
    linarith)
  have hstageStart : (starts j : ℝ) ≤ max u v := by
    by_cases hj : j = 0
    · rw [hj]
      exact hs0.trans (le_max_left _ _)
    · have h := Nat.findGreatest_of_ne_zero
        (P := fun k => starts k ≤ ⌊max u v⌋₊) rfl hj
      exact (show (starts j : ℝ) ≤ ⌊max u v⌋₊ by exact_mod_cast h).trans
        (Nat.floor_le (by dsimp [u, v]; positivity))
  have hmax : max u v ≤ u + 2 := max_le (by linarith) (by
    have h := (abs_le.mp hdist2).2
    linarith)
  have hthresh : (thresholds j : ℝ) - 2 ≤ 4 * sqrt x := by
    have ht : (thresholds j : ℝ) ≤ starts j := by exact_mod_cast hstarts j
    dsimp [u] at hmax
    linarith
  have hcostStage := hthreshold j x hx.le hthresh
  let A : ℕ → ℝ := sharpnessStageValues starts (fun i => (mass i : ℝ))
  let δ : ℕ → ℝ := sharpnessStageValues starts rad
  let hδ := fun n => hrad (sharpnessStageIndex starts n)
  have hAsmall : ∀ n, δ n < 1 / 2 := fun n => hsmall (sharpnessStageIndex starts n)
  have hApos : ∀ n, 1 / 8 < A n := fun n => hmass (sharpnessStageIndex starts n)
  have hcell : ∀ n : ℕ, (n : ℝ) ≤ max u v →
      sharpnessCellLogBound (A n) (δ n) (hδ n) (hApos n) ≤ L j := by
    intro n hn
    exact sharpnessCellLogBoundLePrefix (fun i => (mass i : ℝ)) rad hrad hmass
      (sharpnessStageIndexMonotone starts (Nat.le_floor hn))
  have hlogroot : |log (sqrt x') - log (sqrt x)| ≤ W x / sqrt x :=
    (sharpnessLogRootDistanceBound hx (hWpos x hx).le hsmallx hd).trans
      (div_le_div_of_nonneg_left (hWpos x hx).le hsqrt hsqrtx)
  apply sharpnessRootDerivativeRatio hδ hAsmall hApos hx hx'
    (zero_lt_one.trans hG) hcell
  calc
    L j * |4 * sqrt x' - 4 * sqrt x| + |log (sqrt x') - log (sqrt x)|
        ≤ L j * (4 * W x / sqrt x) + W x / sqrt x :=
      add_le_add (mul_le_mul_of_nonneg_left hdist (hLp j).le) hlogroot
    _ ≤ (4 * L j + 1) * ((W x + 1) / sqrt x) := by
      have hL0 := (hLp j).le
      have hsum : 0 ≤ (4 * L j + 1) / sqrt x := by positivity
      have he : (4 * L j + 1) * ((W x + 1) / sqrt x) =
          L j * (4 * W x / sqrt x) + W x / sqrt x + (4 * L j + 1) / sqrt x := by ring
      rw [he]
      linarith
    _ ≤ log G := hcostStage.le

end LambertDigits.Profiles.Adaptive
