import LambertDigits.Profiles.Adaptive.SharpnessMidpointRates

/-! # Explicit summable-width stage choices for actual midpoint exceptions -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.Sharpness
set_option backward.isDefEq.respectTransparency false

/-- Paper: rem:profile-window-sharpness (Remark F.34), an explicit
stage radius small enough for every one of the first 2(k+1) sources.
-/
def midpointStageRadius (k : ℕ) : ℝ := 1/(10*((k : ℝ)+1)^4)

/-- Paper: rem:profile-window-sharpness (Remark F.34), every chosen
stage radius is strictly positive and lies inside one half-cell.
-/
theorem midpointStageRadiusBounds (k : ℕ) :
    0<midpointStageRadius k ∧ midpointStageRadius k≤1/4 := by
  have hk : 1 ≤ (k : ℝ)+1 := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hp : (1 : ℝ) ≤ ((k : ℝ)+1)^4 := one_le_pow₀ hk
  constructor
  · unfold midpointStageRadius
    positivity
  · unfold midpointStageRadius
    apply (div_le_iff₀ (by positivity : 0<10*((k : ℝ)+1)^4)).mpr
    nlinarith

/-- Paper: rem:profile-window-sharpness (Remark F.34), the actual
finite union cost, including its freely chosen real-scale tolerance.
-/
def midpointStageError (k : ℕ) : ℝ :=
  (2*((k : ℝ)+1))*((8*((k : ℝ)+1)+5)*(8*midpointStageRadius k)+
    2/((k : ℝ)+1)^2)+1/((k : ℝ)+1)

/-- Paper: rem:profile-window-sharpness (Remark F.34), the true
union cost is an explicit vanishing sum of three inverse powers.
-/
theorem midpointStageErrorEq (k : ℕ) :
    midpointStageError k=(64/5 : ℝ)/((k : ℝ)+1)^2+
      8/((k : ℝ)+1)^3+5/((k : ℝ)+1) := by
  unfold midpointStageError midpointStageRadius
  have hk : (k : ℝ)+1≠0 := by positivity
  field_simp
  <;> ring

/-- Paper: rem:profile-window-sharpness (Remark F.34), the exception
mass vanishes even after taking all 2(k+1) neighbouring sources together.
-/
theorem midpointStageErrorTendsto : Tendsto midpointStageError atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ=>(k : ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ=>(k : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat 1)
  have hinv := tendsto_inv_atTop_zero.comp htop
  have h2 := (hinv.pow 2).const_mul (64/5 : ℝ)
  have h3 := (hinv.pow 3).const_mul 8
  have h1 := hinv.const_mul 5
  have h := (h2.add h3).add h1
  have h' : Tendsto (fun k : ℕ=>(64/5 : ℝ)/((k : ℝ)+1)^2+
      8/((k : ℝ)+1)^3+5/((k : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,inv_pow,
      zero_pow (by decide : (2 : ℕ)≠0),zero_pow (by decide : (3 : ℕ)≠0),mul_zero,zero_add] using h
  exact h'.congr' (Eventually.of_forall (fun k=>(midpointStageErrorEq k).symm))

/-- Paper: rem:profile-window-sharpness (Remark F.34), actual
uniform stage thresholds for both factor-counting functions and every phase.
-/
theorem midpointStageEventEventually {B : ℕ} (hB : 2 ≤ B) {f : ℕ→ℕ} (hf : IsFactorCount f)
    (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop,∃hY : 2 ≤ Y,∀phase : ℝ,
      sampleEvent (Window.sourceSample Y hY)
        (fun n=>∃j : Fin (2*(k+1)),nearInteger phase (midpointStageRadius k)
          (4*sqrt (f (n+(j.val+1)) : ℝ))) ≤ midpointStageError k := by
  have h := midpointWindowEventEventually hB hf (show 0<k+1 by omega)
    (midpointStageRadiusBounds k).1
    (show midpointStageRadius k≤1/2 by linarith [(midpointStageRadiusBounds k).2])
    (2*(k+1)) (1/((k : ℝ)+1)) (by positivity)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,midpointStageError] using h

end LambertDigits.Profiles.Adaptive.Sharpness
#print axioms LambertDigits.Profiles.Adaptive.Sharpness.midpointStageErrorTendsto
#print axioms LambertDigits.Profiles.Adaptive.Sharpness.midpointStageEventEventually
