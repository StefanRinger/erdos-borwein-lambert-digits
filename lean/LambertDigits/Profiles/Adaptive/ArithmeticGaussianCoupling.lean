import LambertDigits.Profiles.Adaptive.ArithmeticGaussianError
import LambertDigits.Profiles.Adaptive.DistributionTransport
import LambertDigits.Profiles.Adaptive.PoissonGaussianJoint

/-! # The joint Gaussian limit on the actual arithmetic marginal

The full coupled vector law is transported first; the actual remainder
is then removed by its finite second moment on that same joint source.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Averages
open scoped Classical Topology BigOperators NNReal
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The selected actual arithmetic values converge jointly after the genuine
finite coupling discrepancy and remainder have been removed.
-/
theorem arithmeticGaussianOfCouplings
    {B r : ℕ} {f : ℕ → ℕ} (hf : IsFactorCount f)
    (Y h : ℕ → ℝ) (t : ℝ)
    (hY : ∀ i, 2 ≤ Y i) (hh : ∀ i, 0 < h i)
    (hmu : ∀ i, 0 < Window.mu (Y i))
    (hYtop : Tendsto Y atTop atTop) (hhtop : Tendsto h atTop atTop)
    (hratio : Tendsto (fun i => Window.mu (Y i) / h i) atTop (𝓝 1))
    (hshift : ∀ᶠ i : ℕ in atTop,
      LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i) = h i + t * sqrt (h i))
    (hcenter : Tendsto (fun i => (Window.mu (Y i) - LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i)) /
      sqrt (h i)) atTop (𝓝 0))
    (hrestlim : Tendsto (fun i => LambertDigits.Arithmetic.Model.PaperParameter.nu (Y i) ^ 2 / h i) atTop (𝓝 0))
    (C : ∀ i, ArithmeticCoupling (Y i) (LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i)) 1
      (Window.offsets B (Y i)) (Window.primeWindow (Y i)) (0 : Fin 1))
    (e : ∀ i, Fin r → Offset (Window.offsets B (Y i)))
    (he : ∀ i, Function.Injective (e i))
    (heval : ∀ i j, (e i j).val = j.val + 1)
    (hmom : ∀ i j, (Window.sourceSample (Y i) (hY i)).mean
      (fun n => (Window.remainder f B (Y i) n (e i j) : ℝ) ^ 2) ≤
        Window.remainderMomentConstant * LambertDigits.Arithmetic.Model.PaperParameter.nu (Y i) ^ 2) :
    TendstoInDistribution
      (fun i (n : ℕ) (j : Fin r) => ((f (n + (j.val + 1)) : ℝ) - h i) / sqrt (h i))
      atTop (fun z : Fin r → ℝ => fun j => t + z j)
      (fun i => Window.sourceMeasure (Y i) (hY i))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  let u : ℕ → ℝ≥0 := fun i => ⟨Window.mu (Y i), Window.muNonneg (Y i)⟩
  let P := fun i => DiscreteLaw.toMeasure (C i).law
  let W := fun i (nz : ℕ × (Offset (Window.offsets B (Y i)) → ℕ)) =>
    fun j : Fin r => ((nz.2 (e i j) : ℝ) - Window.mu (Y i)) / sqrt (Window.mu (Y i))
  let V := fun i (nz : ℕ × (Offset (Window.offsets B (Y i)) → ℕ)) =>
    fun j : Fin r => ((nz.2 (e i j) : ℝ) - h i) / sqrt (h i)
  let X := fun i (nz : ℕ × (Offset (Window.offsets B (Y i)) → ℕ)) =>
    fun j : Fin r => ((f (nz.1 + (e i j).val) : ℝ) - h i) / sqrt (h i)
  have hutop : Tendsto (fun i => (u i : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hhtop.eventually_ge_atTop (2 * b),
      hratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with i hi hri
    have hlarge := (lt_div_iff₀ (hh i)).mp hri
    change b ≤ Window.mu (Y i)
    linarith
  have hmiddle (i : ℕ) : mean (Window.primeWindow (Y i)) = Window.mu (Y i) := by
    simp only [mean, Window.mu, one_div]
  have hWmeas : ∀ i, Measurable (W i) := by
    intro i
    exact measurable_of_countable _
  have hW : TendstoInDistribution W atTop (id : (Fin r → ℝ) → (Fin r → ℝ)) P
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
    apply distributionOfEqualJointLaws
      (fun i => Measure.pi (fun _ : Fin r => poissonMeasure (u i))) P
      (fun i => (hWmeas i).aemeasurable) _ (poissonGaussianJoint r u hutop)
    intro i
    have hcoord : (P i).map
        (fun nz : ℕ × (Offset (Window.offsets B (Y i)) → ℕ) => fun j => nz.2 (e i j)) =
        Measure.pi (fun _ : Fin r => poissonMeasure (u i)) := by
      simpa only [P, u, hmiddle i] using
        (C i).modelCoordinateMeasure r (e i) (he i)
    rw [← hcoord, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  have ha : Tendsto (fun i => sqrt (Window.mu (Y i)) / sqrt (h i)) atTop (𝓝 1) := by
    have ht := (Real.continuous_sqrt.tendsto 1).comp hratio
    simpa only [Function.comp_def, sqrt_div (Window.muNonneg _), sqrt_one] using ht
  have hb : Tendsto (fun i => (Window.mu (Y i) - h i) / sqrt (h i)) atTop (𝓝 t) := by
    have ht : Tendsto (fun i =>
        (Window.mu (Y i) - LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i)) / sqrt (h i) + t)
        atTop (𝓝 t) := by simpa only [zero_add] using hcenter.add_const t
    apply ht.congr'
    filter_upwards [hshift] with i hi
    rw [hi]
    field_simp [(sqrt_pos.2 (hh i)).ne']
    ring
  have haff := distributionAffine P r hWmeas hW
    (fun i => sqrt (Window.mu (Y i)) / sqrt (h i))
    (fun i => (Window.mu (Y i) - h i) / sqrt (h i)) ha hb
  have hV : TendstoInDistribution V atTop (fun z : Fin r → ℝ => fun j => t + z j) P
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
    refine TendstoInDistribution.congr ?_ ?_ haff
    · intro i
      apply Filter.Eventually.of_forall
      intro nz
      funext j
      dsimp only [W, V]
      field_simp [(sqrt_pos.2 (hh i)).ne', (sqrt_pos.2 (hmu i)).ne']
      ring
    · apply Filter.Eventually.of_forall
      intro z
      funext j
      simp only [id_eq, one_mul, add_comm]
  have hX : TendstoInDistribution X atTop (fun z : Fin r → ℝ => fun j => t + z j) P
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
    apply slutskyChangingSourcesStrict P
      (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _) hV
    intro ε hε
    have hdelta : Tendsto (fun i => 4 / LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i) ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp
          (LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.comp hYtop))
    have hbound : Tendsto (fun i => 4 / LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i) ^ 4 +
        (r : ℝ) * (Window.remainderMomentConstant * LambertDigits.Arithmetic.Model.PaperParameter.nu (Y i) ^ 2) / (ε ^ 2 * h i))
        atTop (𝓝 0) := by
      convert hdelta.add (hrestlim.const_mul ((r : ℝ) * Window.remainderMomentConstant / ε ^ 2))
        using 1
      · funext i
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      · ring
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun i => Window.arithmeticModelError (hY i) hf (C i) r (e i)
        (hh i) hε (hmom i)) hbound
  apply distributionOfEqualJointLaws P
    (fun i => Window.sourceMeasure (Y i) (hY i))
    (fun _ => (measurable_of_countable _).aemeasurable) _ hX
  intro i
  have hmarg := Window.couplingSourceMeasure (hY i) (C i)
  rw [← hmarg, Measure.map_map (measurable_of_countable _) measurable_fst]
  congr 1
  funext nz j
  simp only [X, Function.comp_def, heval i j]

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.arithmeticGaussianOfCouplings
