import LambertDigits.Profiles.Adaptive.ProfilePhaseMeans
import LambertDigits.Digits.Laws.ScalesNormality
import LambertDigits.Poisson.Hits.PositionsComplex

/-! # The existing natural normality-Weyl theorem on the actual source

The canonical integer-prefix
identity and the already proved natural scale theorem are connected directly.
-/
noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages (Sample)
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
The actual profile tail is the true scalar orbit modulo integers.
-/
theorem profileOrbitPhase {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B) (q : ℤ) (m : ℕ) :
    phaseChar ((q : ℝ) * profileOrbit B f ψ m) =
      phaseChar ((q : ℝ) * ((B : ℝ) ^ m * profileSeries B f ψ)) := by
  have he := LambertDigits.Averages.fract_pow_mul_additiveSeries_eq
    (B := B) (f := fun n => ψ (f n)) (by omega : B ≠ 0)
    (profileSeriesSummable hf hK hB) m
  change Int.fract ((B : ℝ) ^ m * profileSeries B f ψ) =
    Int.fract (profileOrbit B f ψ m) at he
  calc
    _ = phaseChar ((q : ℝ) * Int.fract (profileOrbit B f ψ m)) :=
      (phaseChar_int_mul_fract q _).symm
    _ = phaseChar ((q : ℝ) * Int.fract ((B : ℝ) ^ m * profileSeries B f ψ)) := by rw [he]
    _ = _ := phaseChar_int_mul_fract q _

/-- Paper: prop:bounded (Proposition F.33), Equation bounded:limit.
The actual source complex mean has its literal cardinal normalization.
-/
theorem sourceComplexMeanEq {Y : ℝ} (hY : 2 ≤ Y) (F : ℕ → ℂ) :
    (Window.sourceSample Y hY).complexMean F =
      (∑ n ∈ Window.source Y, F n) / ((Window.source Y).card : ℂ) := by
  simp only [Window.sourceSample, Sample.complexMean, Sample.uniformOn,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    div_mul_eq_mul_div, one_mul, sum_div]

/-- Paper: prop:bounded (Proposition F.33), final contradiction.
Natural normality forces the genuine uniform source means to zero on
every divergent sequence of real scales and every nonzero integer frequency.
-/
theorem sourceNormalWeyl {B : ℕ} (hB : 2 ≤ B) {x : ℝ}
    (hnormal : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)
    (Y : ℕ → ℝ) (hY : ∀ i, 2 ≤ Y i) (hYtop : Tendsto Y atTop atTop)
    (q : ℤ) (hq : q ≠ 0) :
    Tendsto (fun i => (Window.sourceSample (Y i) (hY i)).complexMean
      (fun n => phaseChar ((q : ℝ) * ((B : ℝ) ^ n * x)))) atTop (𝓝 0) := by
  let a := fun n : ℕ => phaseChar ((q : ℝ) * ((B : ℝ) ^ n * x))
  have hscale : Tendsto (fun i => scaleMean a (Y i)) atTop (𝓝 0) :=
    (normal_fourier_scale hB hnormal hq).comp hYtop
  have herror : Tendsto (fun i =>
      ‖(Window.sourceSample (Y i) (hY i)).complexMean a - scaleMean a (Y i)‖)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun i => norm_nonneg _) _ (hYtop.const_div_atTop 1)
    intro i
    rw [sourceComplexMeanEq]
    change ‖LambertDigits.Poisson.Hits.meanFinC (LambertDigits.Arithmetic.Model.sample (Y i)) a - scaleMean a (Y i)‖ ≤ _
    exact LambertDigits.Poisson.Hits.norm_uniformC_sub_scaleMean_le a
      (fun n => (norm_phaseChar _).le) (by linarith [hY i])
  have hzero : Tendsto (fun i =>
      (Window.sourceSample (Y i) (hY i)).complexMean a - scaleMean a (Y i))
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr herror
  have hsum := hzero.add hscale
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Paper: prop:bounded (Proposition F.33), final contradiction.
Centering by arbitrary integer centers preserves the vanishing norm forced
by normality; the frequency can also be negative.
-/
theorem centeredNormalWeyl {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B)
    (hnormal : LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ))
    (Y : ℕ → ℝ) (hY : ∀ i, 2 ≤ Y i) (hYtop : Tendsto Y atTop atTop)
    (h : ℕ → ℕ) (q : ℤ) (hq : q ≠ 0) :
    Tendsto (fun i => ‖(Window.sourceSample (Y i) (hY i)).complexMean
      (fun n => phaseChar ((q : ℝ) * profileOrbit B f (centeredCoefficients ψ (h i)) n))‖)
      atTop (𝓝 0) := by
  have hw := (sourceNormalWeyl hB hnormal Y hY hYtop q hq).norm
  simp only [norm_zero] at hw
  have heq (i : ℕ) :
      ‖(Window.sourceSample (Y i) (hY i)).complexMean
        (fun n => phaseChar ((q : ℝ) * profileOrbit B f (centeredCoefficients ψ (h i)) n))‖ =
      ‖(Window.sourceSample (Y i) (hY i)).complexMean
        (fun n => phaseChar ((q : ℝ) * ((B : ℝ) ^ n * profileSeries B f ψ)))‖ := by
    have hc := centeredOrbitMeanNorm (Window.sourceSample _ (hY i))
      (fun n => n) hf hK hB (h i) q
    simp_rw [profileOrbitPhase hf hK hB] at hc
    exact hc
  apply hw.congr'
  exact Eventually.of_forall fun i => (heq i).symm

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.profileOrbitPhase
#print axioms LambertDigits.Profiles.Adaptive.sourceComplexMeanEq
#print axioms LambertDigits.Profiles.Adaptive.sourceNormalWeyl
#print axioms LambertDigits.Profiles.Adaptive.centeredNormalWeyl
