import LambertDigits.Profiles.Adaptive.SharpnessEnumeration
import LambertDigits.Profiles.Adaptive.ProfileWeyl

/-! # A single diagonal schedule gives all actual nonnormality conclusions -/
noncomputable section
open Filter Real
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Laws

/-- Paper: rem:profile-window-sharpness (Remark F.34), any schedule
of real scales bounded below by its index diverges on all real thresholds.
-/
theorem sharpnessScalesTendsto (Y : ℕ → ℝ) (hY : ∀k : ℕ,(k : ℝ)≤Y k) :
    Tendsto Y atTop atTop := by
  apply tendsto_atTop.mpr
  intro r
  obtain ⟨N,hN⟩ := exists_nat_ge r
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hN.trans ((Nat.cast_le.mpr hk).trans (hY k))

/-- Paper: rem:profile-window-sharpness (Remark F.34), a true recurring
pair with a fixed positive reference gap and vanishing comparison error
contradicts natural normality via the already proved dyadic Weyl theorem.
-/
theorem sharpnessFixedPairNotNormal
    (value : ℕ → (ℕ → ℕ) → ℝ) (gap : ℕ → (ℕ → ℕ) → ℝ)
    (Y error : ℕ → ℝ) (hY : ∀k,2≤Y k) (hlarge : ∀k : ℕ,(k : ℝ)≤Y k)
    (herror : Tendsto error atTop (𝓝 0))
    (hbound : ∀k : ℕ,gap (sharpnessStageBase k) (sharpnessStageCount k)-error k≤
      ‖(Window.sourceSample (Y k) (hY k)).complexMean (fun n =>
        phaseChar ((sharpnessStageBase k : ℝ)^n*
          value (sharpnessStageBase k) (sharpnessStageCount k)))‖)
    {B : ℕ} (hB : 2≤B) (f : ℕ → ℕ) (hgap : 0<gap B f) (code : ℕ)
    (hbase : ∀t,sharpnessStageBase (Nat.pair code t)=B)
    (hcount : ∀t,sharpnessStageCount (Nat.pair code t)=f) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (value B f) := by
  intro hnormal
  let I : ℕ → ℕ := fun t => Nat.pair code t
  have hI : Tendsto I atTop atTop := sharpnessPairOccurrencesTendsto code
  have hscales : Tendsto (fun t => Y (I t)) atTop atTop :=
    (sharpnessScalesTendsto Y hlarge).comp hI
  have hz := (sourceNormalWeyl hB hnormal (fun t => Y (I t))
    (fun t => hY (I t)) hscales (1 : ℤ) (by norm_num)).norm
  simp only [Int.cast_one,one_mul,norm_zero] at hz
  have hl := (tendsto_const_nhds (x := gap B f)).sub (herror.comp hI)
  simp only [sub_zero] at hl
  have hle : gap B f≤0 := le_of_tendsto_of_tendsto hl hz (Eventually.of_forall (fun t => by
    have h := hbound (I t)
    simpa only [I,Function.comp_def,hbase t,hcount t] using h))
  exact (not_le_of_gt hgap) hle

/-- Paper: rem:profile-window-sharpness (Remark F.34), the single
explicit base/counter schedule transfers its actual stage estimates to
nonnormality for both factor counts and every respective integer base.
-/
theorem sharpnessDiagonalNotNormal
    (value : ℕ → (ℕ → ℕ) → ℝ) (gap : ℕ → (ℕ → ℕ) → ℝ)
    (Y error : ℕ → ℝ) (hY : ∀k,2≤Y k) (hlarge : ∀k : ℕ,(k : ℝ)≤Y k)
    (herror : Tendsto error atTop (𝓝 0))
    (hgap : ∀B : ℕ,2≤B → ∀f : ℕ → ℕ,IsFactorCount f → 0<gap B f)
    (hbound : ∀k : ℕ,gap (sharpnessStageBase k) (sharpnessStageCount k)-error k≤
      ‖(Window.sourceSample (Y k) (hY k)).complexMean (fun n =>
        phaseChar ((sharpnessStageBase k : ℝ)^n*
          value (sharpnessStageBase k) (sharpnessStageCount k)))‖) :
    ∀f : ℕ → ℕ,IsFactorCount f → ∀B : ℕ,2≤B →
      ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (value B f) := by
  intro f hf B hB
  have hg := hgap B hB f hf
  rcases hf with rfl | rfl
  · exact sharpnessFixedPairNotNormal value gap Y error hY hlarge herror hbound hB _ hg
      (2*(B-2)) (fun t => (sharpnessOmegaOccurrence hB t).1)
      (fun t => (sharpnessOmegaOccurrence hB t).2)
  · exact sharpnessFixedPairNotNormal value gap Y error hY hlarge herror hbound hB _ hg
      (2*(B-2)+1) (fun t => (sharpnessBigOmegaOccurrence hB t).1)
      (fun t => (sharpnessBigOmegaOccurrence hB t).2)

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.sharpnessFixedPairNotNormal
#print axioms LambertDigits.Profiles.Adaptive.sharpnessDiagonalNotNormal
