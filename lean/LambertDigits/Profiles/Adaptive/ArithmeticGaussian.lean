import LambertDigits.Profiles.Adaptive.ArithmeticGaussianCoupling

/-! # The automatic joint Gaussian theorem for the actual arithmetic samples

All arithmetic coupling witnesses and remainder moments are supplied by
the proved window lemma. A finite initial segment is removed only inside
the proof, and then the original whole sequence is restored.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Averages
open scoped Classical Topology BigOperators NNReal
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem fixedOffsetsEventually {B : ℕ} (hB : 2 ≤ B) (r : ℕ) :
    ∀ᶠ Y : ℝ in atTop, r ≤ Window.length B Y := by
  have hlog : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  filter_upwards [LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop
    ((r : ℝ) * log (B : ℝ) / 5)] with Y hY
  have hbound : (r : ℝ) ≤ 5 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    linarith
  exact_mod_cast hbound.trans (Nat.le_ceil (5 * LambertDigits.Arithmetic.Model.PaperParameter.lambda Y / log (B : ℝ)))

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem arithmeticGaussian {B r : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (Y h : ℕ → ℝ) (t : ℝ)
    (hY : ∀ i, 2 ≤ Y i) (hh : ∀ i, 0 < h i)
    (hYtop : Tendsto Y atTop atTop) (hhtop : Tendsto h atTop atTop)
    (hratio : Tendsto (fun i => Window.mu (Y i) / h i) atTop (𝓝 1))
    (hshift : ∀ᶠ i : ℕ in atTop,
      LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i) = h i + t * sqrt (h i))
    (hcenter : Tendsto (fun i => (Window.mu (Y i) - LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i)) /
      sqrt (h i)) atTop (𝓝 0))
    (hrestlim : Tendsto (fun i => LambertDigits.Arithmetic.Model.PaperParameter.nu (Y i) ^ 2 / h i) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun i (n : ℕ) (j : Fin r) => ((f (n + (j.val + 1)) : ℝ) - h i) / sqrt (h i))
      atTop (fun z : Fin r → ℝ => fun j => t + z j)
      (fun i => Window.sourceMeasure (Y i) (hY i))
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  have hmu : ∀ᶠ i : ℕ in atTop, 0 < Window.mu (Y i) := by
    filter_upwards [hratio.eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with i hi
    have hlarge := (lt_div_iff₀ (hh i)).mp hi
    nlinarith [hh i]
  have hgood : ∀ᶠ i : ℕ in atTop,
      Nonempty (ArithmeticCoupling (Y i) (LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y i)) 1
        (Window.offsets B (Y i)) (Window.primeWindow (Y i)) (0 : Fin 1)) ∧
      r ≤ Window.length B (Y i) ∧ 0 < Window.mu (Y i) ∧
      (∀ j : Offset (Window.offsets B (Y i)),
        (Window.sourceSample (Y i) (hY i)).mean
          (fun n => (Window.remainder f B (Y i) n j : ℝ) ^ 2) ≤
            Window.remainderMomentConstant * LambertDigits.Arithmetic.Model.PaperParameter.nu (Y i) ^ 2) := by
    filter_upwards [hYtop.eventually (Window.couplingEventually hB),
      hYtop.eventually (fixedOffsetsEventually hB r), hmu,
      hYtop.eventually (Window.remainderSecondMomentEventually hB hf)]
      with i hC hK hmu hmom
    obtain ⟨hYi, hmom⟩ := hmom
    exact ⟨hC, hK, hmu, hmom⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  let C (i : ℕ) : ArithmeticCoupling (Y (i + N)) (LambertDigits.Arithmetic.Model.PaperParameter.lambda (Y (i + N))) 1
      (Window.offsets B (Y (i + N))) (Window.primeWindow (Y (i + N))) (0 : Fin 1) :=
    Classical.choice (hN (i + N) (by omega)).1
  let e (i : ℕ) : Fin r → Offset (Window.offsets B (Y (i + N))) :=
    fun j => ⟨j.val + 1, mem_Icc.mpr ⟨by omega,
      (Nat.succ_le_of_lt j.isLt).trans (hN (i + N) (by omega)).2.1⟩⟩
  have he (i : ℕ) : Function.Injective (e i) := by
    intro j k hjk
    have heq := congrArg Subtype.val hjk
    change j.val + 1 = k.val + 1 at heq
    apply Fin.ext
    omega
  have hgauss := arithmeticGaussianOfCouplings hf
    (fun i => Y (i + N)) (fun i => h (i + N)) t
    (fun i => hY (i + N)) (fun i => hh (i + N))
    (fun i => (hN (i + N) (by omega)).2.2.1)
    (hYtop.comp (tendsto_add_atTop_nat N)) (hhtop.comp (tendsto_add_atTop_nat N))
    (hratio.comp (tendsto_add_atTop_nat N))
    ((tendsto_add_atTop_nat N).eventually hshift)
    (hcenter.comp (tendsto_add_atTop_nat N)) (hrestlim.comp (tendsto_add_atTop_nat N))
    C e he (fun _ _ => rfl)
    (fun i j => (hN (i + N) (by omega)).2.2.2 (e i j))
  refine ⟨fun _ => (measurable_of_countable _).aemeasurable,
    (show Measurable (fun z : Fin r → ℝ => fun j => t + z j) by fun_prop).aemeasurable,
    ?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  convert! hgauss.tendsto using 1 <;> rfl

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.fixedOffsetsEventually
#print axioms LambertDigits.Profiles.Adaptive.arithmeticGaussian
