import LambertDigits.Profiles.Adaptive.SharpnessRootTransform

/-! # The explicitly stated integral-endpoint root increments -/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), rounding the
root interval length down still leaves a whole midpoint bump at large x.
-/
theorem sharpnessFlooredRootWindowLength {x : ℝ} (hx : 64 ≤ x) :
    4*sqrt x+3/2 ≤ 4*sqrt (x+(⌊sqrt x⌋₊ : ℝ)) := by
  have hx0 : 0 ≤ x := by linarith
  have hs : 8 ≤ sqrt x := le_sqrt_of_sq_le (by nlinarith : (8 : ℝ)^2 ≤ x)
  have ht : 0 ≤ x+(⌊sqrt x⌋₊ : ℝ) := by positivity
  have hfloor := Nat.lt_floor_add_one (sqrt x)
  have hsquare : (sqrt x+3/8)^2 ≤ (sqrt (x+(⌊sqrt x⌋₊ : ℝ)))^2 := by
    rw [sq_sqrt ht]
    nlinarith [sq_sqrt hx0]
  have hle := (sq_le_sq₀ (by positivity : 0 ≤ sqrt x+3/8)
    (sqrt_nonneg (x+(⌊sqrt x⌋₊ : ℝ)))).mp hsquare
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), the same actual
cell mass controls the rounded-root interval, with no derivative hypothesis.
-/
theorem sharpnessFlooredRootIncrementLower {A δ : ℕ→ℝ} (hδ : ∀n,0<δ n)
    (hsmall : ∀n,δ n≤1/4) (hA : ∀n,1/8<A n) {x : ℝ} (hx : 64 ≤ x) :
    A (sharpnessRootCell x)-1/8 ≤
      sharpnessRootProfile A δ hδ (x+(⌊sqrt x⌋₊ : ℝ))-
        sharpnessRootProfile A δ hδ x := by
  have hx1 : 1 ≤ x := by linarith
  have hs : 1 ≤ sqrt x := by simpa using sqrt_le_sqrt hx1
  have hnlo := Nat.le_ceil (4*sqrt x-1/4)
  have hnhi := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*sqrt x-1/4)).le
  have hwin := sharpnessFlooredRootWindowLength hx
  have hd := hsmall (sharpnessRootCell x)
  dsimp [sharpnessRootCell] at hd
  apply sharpnessPrimitiveIncrementLower hδ (fun n=>by linarith [hsmall n])
    hA (sharpnessRootCell x) (by positivity)
  · dsimp [sharpnessRootCell] at hnlo ⊢
    linarith
  · dsimp [sharpnessRootCell] at hnhi ⊢
    linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), the constructed
increments diverge for floored-root lengths through all real starting points.
-/
theorem sharpnessFlooredRootIncrementsDiverge {A δ : ℕ→ℝ} (hδ : ∀n,0<δ n)
    (hsmall : ∀n,δ n≤1/4) (hA : ∀n,1/8<A n) (hdiv : Tendsto A atTop atTop) :
    Tendsto (fun x : ℝ=>sharpnessRootProfile A δ hδ (x+(⌊sqrt x⌋₊ : ℝ))-
      sharpnessRootProfile A δ hδ x) atTop atTop := by
  have hd : Tendsto (fun x : ℝ=>A (sharpnessRootCell x)-1/8) atTop atTop := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      tendsto_atTop_add_const_right atTop (-(1/8 : ℝ)) (hdiv.comp sharpnessRootCellTendsto)
  apply tendsto_atTop_mono' atTop ?_ hd
  filter_upwards [eventually_ge_atTop (64 : ℝ)] with x hx
  exact sharpnessFlooredRootIncrementLower hδ hsmall hA hx

/-- Paper: rem:profile-window-sharpness (Remark F.34), the explicitly
stated natural endpoints n and n+floor(sqrt n) have divergent increments.
-/
theorem sharpnessIntegerRootIncrementsDiverge {A δ : ℕ→ℝ} (hδ : ∀n,0<δ n)
    (hsmall : ∀n,δ n≤1/4) (hA : ∀n,1/8<A n) (hdiv : Tendsto A atTop atTop) :
    Tendsto (fun n : ℕ=>sharpnessRootProfile A δ hδ ((n+⌊sqrt (n : ℝ)⌋₊ : ℕ) : ℝ)-
      sharpnessRootProfile A δ hδ (n : ℝ)) atTop atTop := by
  simpa only [Function.comp_def,Nat.cast_add] using
    (sharpnessFlooredRootIncrementsDiverge hδ hsmall hA hdiv).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n : ℝ)) atTop atTop)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessIntegerRootIncrementsDiverge
