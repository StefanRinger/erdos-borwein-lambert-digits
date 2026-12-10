import LambertDigits.Profiles.Adaptive.SharpnessDerivativeBounds

/-! # Logarithmic comparison across the actual smooth cell boundaries -/
noncomputable section
open Real Set Filter Finset
open scoped Classical Topology ContDiff BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), derivative
agreement on closed cells follows from one-sided uniqueness, so the
integer gluing boundaries are included in the estimate.
-/
theorem sharpnessVelocityDerivOnCell {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (n : ℕ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (sharpnessVelocity A δ hδ) ((n : ℝ) + u) =
      deriv (sharpnessCellVelocity (A n) (δ n) (hδ n)) u := by
  have hg : HasDerivAt (fun v : ℝ => sharpnessVelocity A δ hδ ((n : ℝ) + v))
      (deriv (sharpnessVelocity A δ hδ) ((n : ℝ) + u)) u := by
    simpa only [mul_one, Function.comp_def] using
      (((sharpnessVelocitySmooth A δ hδ hsmall).differentiable (by simp)
        ((n : ℝ) + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add (n : ℝ)))
  have hc := ((sharpnessCellVelocitySmooth (A n) (hδ n)).differentiable
    (by simp) u).hasDerivAt.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hc' : HasDerivWithinAt
      (fun v : ℝ => sharpnessVelocity A δ hδ ((n : ℝ) + v))
      (deriv (sharpnessCellVelocity (A n) (δ n) (hδ n)) u)
      (Icc (0 : ℝ) 1) u :=
    hc.congr_of_mem (fun v hv => sharpnessVelocityOnCell hδ hsmall n hv) hu
  exact (hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)).symm.trans
    (hc'.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu))

/-- Paper: rem:profile-window-sharpness (Remark F.34), the local
logarithmic derivative is bounded by the genuine template of the cell
containing the argument.
-/
theorem sharpnessVelocityLogDerivativeLe {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    {y : ℝ} (hy : 0 ≤ y) :
    |deriv (sharpnessVelocity A δ hδ) y / sharpnessVelocity A δ hδ y| ≤
      sharpnessCellLogBound (A ⌊y⌋₊) (δ ⌊y⌋₊) (hδ ⌊y⌋₊) (hA ⌊y⌋₊) := by
  let n : ℕ := ⌊y⌋₊
  have hu : y - (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hy)
    · have h := Nat.lt_floor_add_one y
      dsimp [n]
      linarith
  have h := sharpnessCellLogBoundSpec (A n) (δ n) (hδ n) (hA n) hu
  rw [← sharpnessVelocityDerivOnCell hδ hsmall n hu,
    ← sharpnessVelocityOnCell hδ hsmall n hu] at h
  have he : (n : ℝ) + (y - n) = y := by ring
  simpa only [he] using h

/-- Paper: rem:profile-window-sharpness (Remark F.34), integration of
the bounded logarithmic derivative across any number of cell or stage
boundaries. The bound is supplied only for the finitely many actual
templates which the interval can meet.
-/
theorem sharpnessVelocityLogDifference {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    {u v L : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hL : ∀ n : ℕ, (n : ℝ) ≤ max u v →
      sharpnessCellLogBound (A n) (δ n) (hδ n) (hA n) ≤ L) :
    |log (sharpnessVelocity A δ hδ v) - log (sharpnessVelocity A δ hδ u)| ≤
      L * |v - u| := by
  let V := sharpnessVelocity A δ hδ
  have hpos (z : ℝ) (hz : z ∈ Icc (min u v) (max u v)) : 0 < V z :=
    sharpnessVelocityPositive hδ hsmall hA ((le_min hu hv).trans hz.1)
  have hd (z : ℝ) (hz : z ∈ Icc (min u v) (max u v)) :
      HasDerivAt (fun y => log (V y)) (deriv V z / V z) z :=
    (((sharpnessVelocitySmooth A δ hδ hsmall).differentiable (by simp) z).hasDerivAt.log
      (hpos z hz).ne')
  have hbound (z : ℝ) (hz : z ∈ Icc (min u v) (max u v)) :
      ‖deriv (fun y => log (V y)) z‖ ≤ L := by
    rw [(hd z hz).deriv, Real.norm_eq_abs]
    have hz0 : 0 ≤ z := (le_min hu hv).trans hz.1
    exact (sharpnessVelocityLogDerivativeLe hδ hsmall hA hz0).trans
      (hL ⌊z⌋₊ ((Nat.floor_le hz0).trans hz.2))
  have h := (convex_Icc (min u v) (max u v)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) hbound
    (show u ∈ Icc (min u v) (max u v) from ⟨min_le_left _ _, le_max_left _ _⟩)
    (show v ∈ Icc (min u v) (max u v) from ⟨min_le_right _ _, le_max_right _ _⟩)
  simpa only [Real.norm_eq_abs] using h

end LambertDigits.Profiles.Adaptive
