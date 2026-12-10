import LambertDigits.Profiles.Adaptive.ExamplesLogAnalysis
import LambertDigits.Profiles.Adaptive.ExamplesPowers

/-! # The logarithmic normality and nonnormality examples of Corollary
-/
noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: cor:sqrt (Corollary 8.3(a)), the positive smooth-profile adapter. -/
theorem smoothProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {φ : ℝ → ℝ} {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (hψ : IntegerRealization φ ψ)
    {B : ℕ} (hB : 2 ≤ B)
    (hdiv : Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  (smoothProfileCriterion hpositive hf hφ hψ hB).mpr hdiv

/-- Paper: cor:sqrt (Corollary 8.3(a)), the x log x profile. -/
theorem xLogXProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => x * log x) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  smoothProfileNormal hpositive hf xLogXSmooth hψ hB xLogXSpread

/-- Paper: cor:sqrt (Corollary 8.3(b)), log(1+x) has bounded spread. -/
theorem logOneAddBoundedSpread :
    BoundedSpread (fun n : ℕ => deriv (fun x : ℝ => log (1 + x)) (n : ℝ)) := by
  refine ⟨id, 1, tendsto_id, ?_⟩
  intro n
  exact logOneAddSpreadLeOne (Nat.cast_nonneg n)

/-- Paper: cor:sqrt (Corollary 8.3(b)), log(1+x) is nonnormal in every base. -/
theorem logProfileNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => log (1 + x)) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  obtain ⟨N, hφ⟩ := logOneAddSmooth
  obtain ⟨Nψ, _, hK⟩ := smoothFloorProfile hφ hψ
  exact boundedSpreadNonNormality f ψ Nψ 1 2
    (fun n : ℕ => deriv (fun x : ℝ => log (1 + x)) (n : ℝ)) B
    hf hK hB logOneAddBoundedSpread

/-- Paper: cor:sqrt (Corollary 8.3(a)), the general slow-root-factor adapter. -/
theorem rootProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    {L : ℝ → ℝ} {N : ℕ} (hL : SlowRootFactor L N)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => sqrt x * L x) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  obtain ⟨M, hφ⟩ := rootProfileSmooth hL
  exact smoothProfileNormal hpositive hf hφ hψ hB (rootProfileSpread hL)

/-- Paper: cor:sqrt (Corollary 8.3(a)), sqrt(x) log(2+x). -/
theorem rootLogProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x => sqrt x * log (2+x)) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  rootProfileNormal hpositive hf (shiftedLogSlowRootFactor 2 (by norm_num)) hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a)), sqrt(x) log log(e^e+x). -/
theorem rootLogLogProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x => sqrt x * log (log (exp (exp 1)+x))) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  rootProfileNormal hpositive hf (shiftedLogLogSlowRootFactor (exp (exp 1)) le_rfl) hψ hB

end LambertDigits.Profiles.Adaptive
