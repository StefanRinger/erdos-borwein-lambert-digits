import LambertDigits.Pairs.Arithmetic.TamePlusSignedMoments
import LambertDigits.Pairs.Arithmetic.TamePlusWindows

/-! # The literal signed-mean alternative for tame-plus Poisson words -/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
coupled model windows use only convergence of the raw source pair mean. -/
theorem tamePlusModelWindowsOfMean {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (hm : Tendsto (fun Y => dilationCollisionMean_f f Y (1/2)) l (𝓝 (1/2)))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windowFamily (words Y (1/2)) (TameParameters.x0 C Y) (ell Y) R)
      (fun _ _ => 1) (theta Y)) l (𝓝 0) := by
  refine window_error_tendsto_moments l
    (I := fun Y => TameParameters.I C Y (1/2)) (c := LambertDigits.Additive.Model.TameModel.codegree C) (mStar := mStar)
    (fun Y => arithToKernel (F Y))
    (fun Y => arrayMultiplicity C Y (1/2) (goodClass C Y))
    1 R (1/2) 1 hR (by norm_num) (by exact_mod_cast hR) (by norm_num)
    (fun Y _ => windowFamily (words Y (1/2)) (TameParameters.x0 C Y) (ell Y) R)
    (fun _ _ _ => 1) eta0 theta
    (kernel_geometry_eventually hf.additive C hC hl F hF) ?_ ?_ ?_
    (kernel_reference_eventually f C hl F hF)
    (kernel_window_scheme_eventually f C hl F hF R hR) ?_ ?_
    ((poisson_incidence_cell_ratio C).mono_left hl)
    (kernel_codegree_budget_tendsto f C hC1 hl F hF)
    (kernel_s2_star_tendsto f C hC1 hl F hF)
    (kernel_first_moment_f hf.additive C hC1 hC hl F hF) ?_
  · exact (poisson_cell_pos C).filter_mono hl
  · exact (poisson_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (poisson_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2)
  · exact Eventually.of_forall (fun _ _ _ => by norm_num)
  · exact Eventually.of_forall (fun _ _ _ => le_rfl)
  · simpa only [arith_to_kernel_p2, arith_to_kernel_qlambda] using
      tamePlusPositivePairError hf C hC hl F hF hm

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), all original
source characteristic windows on exactly the supplied filter of scales,
under the signed mean limsup assumption. -/
theorem tamePlusCharacteristicOfSignedUpper {f : ℕ → ℕ}
    (hf : Class f) (hz : tame f) {l : Filter ℝ} (hl : l ≤ atTop)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess f Y : EReal)) l ≤ 0)
    (R : ℕ) (hR : 0 < R) (theta : Fin R → ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m =>
      windowVectorTest theta (fun j => H f (m+(j.val+1)))))
      l (𝓝 (LambertDigits.Digits.Laws.poissonMinus R theta)) := by
  have hm := tamePlusMeanOfSignedUpper hf hz hl hu
  obtain ⟨C,hC1,hC⟩ := hz
  have hmodel := tamePlusModelWindowsOfMean hf C hC1 hC hl
    (poissonModelFamily f C) ((poisson_model_family_eventually f C).filter_mono hl)
    hm R hR (fun _ => theta)
  have hrestore := dilation_error_f_tendsto hf C hC1 hC hl
    (poissonModelFamily f C)
    ((poisson_model_family_eventually f C).filter_mono hl) R hR theta hmodel
  have hY : Tendsto (fun Y : ℝ => Y) l atTop := tendsto_id.mono_left hl
  have hk := LambertDigits.Probability.dilation_absolute_limit (test_f f R theta)
    (fun m => (norm_test_f f R theta m).le) (fun Y : ℝ => Y)
    D (LambertDigits.Digits.Laws.poissonMinus R theta) hY
    (Eventually.of_forall D_pos) hrestore
  apply hk.congr'
  filter_upwards [(eventually_ge_atTop (0:ℝ)).filter_mono hl] with Y hY0
  exact LambertDigits.Poisson.Hits.kernel_scales_mean_eq_digits (test_f f R theta) hY0

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the signed
limsup hypothesis suffices for every joint tame-plus window on the
unchanged set of scales. -/
theorem tamePlusWindowsOfSignedUpper {f : ℕ → ℕ}
    (hf : Class f) (hz : tame f) (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess f Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) :
    windowPoissonOn (H f) Ys := by
  intro R hR theta
  exact tamePlusCharacteristicOfSignedUpper hf hz inf_le_left hu R (by omega) theta

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the genuine
preimage vector converges to independent Poisson variables under the
signed mean hypothesis on the original scales. -/
theorem tamePlusJointOfSignedUpper {f : ℕ → ℕ}
    (hf : Class f) (hz : tame f) (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess f Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) {R : ℕ} (rho : Fin R → ℤ)
    (hrho : Function.Injective rho) :
    Tendsto (LambertDigits.Poisson.Hits.scalesVectorDistribution (LambertDigits.Poisson.Hits.countAtShift (H f) rho))
      (atTop ⊓ 𝓟 Ys) (𝓝 (LambertDigits.Probability.poissonVectorDistribution (fun _ : Fin R => 1))) :=
  LambertDigits.Poisson.Hits.patterns_poisson_weak (tamePlusWindowsOfSignedUpper hf hz Ys hu) rho hrho

/-- Paper: cor:res-natural-conditional (Corollary 3.10), tame-plus
extension with the weaker all-scale signed-mean input.
-/
theorem tamePlusNaturalWordsOfSignedUpper {f : ℕ → ℕ}
    (hf : Class f) (hz : tame f)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess f Y : EReal)) atTop ≤ 0) :
    UnmarkedNaturalWordLaws (H f) := by
  apply naturalWordsOfWindows
  exact tamePlusWindowsOfSignedUpper hf hz Set.univ (by simpa using hu)

/-- Paper: prop:arith-interface (Proposition 3.3(ii)), the actual
multiplicity-Omega plus count obeys the signed-mean window law. -/
theorem bigOmegaPlusWindowsOfSignedUpper (Ys : Set ℝ)
    (hu : limsup (fun Y : ℝ => (tamePlusSignedExcess ArithmeticFunction.cardFactors Y : EReal))
      (atTop ⊓ 𝓟 Ys) ≤ 0) : windowPoissonOn bigOmegaPlusCount Ys := by
  rw [bigOmegaPlusCountEq]
  exact tamePlusWindowsOfSignedUpper bigOmegaClass bigOmegaTame Ys hu

end LambertDigits.Pairs.Arithmetic

#print axioms LambertDigits.Pairs.Arithmetic.tamePlusCharacteristicOfSignedUpper
#print axioms LambertDigits.Pairs.Arithmetic.tamePlusJointOfSignedUpper
#print axioms LambertDigits.Pairs.Arithmetic.bigOmegaPlusWindowsOfSignedUpper
