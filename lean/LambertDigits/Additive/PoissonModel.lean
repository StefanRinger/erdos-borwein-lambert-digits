import LambertDigits.Additive.Model.TamePoissonKernelRates
import LambertDigits.Additive.Model.TameIntensityLowerValue
import LambertDigits.Additive.PairMoments
import LambertDigits.Poisson.Hits.WindowRates

/-!
# Poisson window limits for the actual tame additive model

All geometry, atom, budget, and moment hypotheses are established for
the actual f-lists. The sole analytic input needed here is the positive
full dilation excess of the same function. The absolute value remains
inside the mean over initial residue classes and windows.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Only the unchanged scalar reference parameters.
Paper: thm:additive-shift (Theorem 4.1(ii)), reused Poisson model limit. -/
theorem poisson_reference_parameter_eventually :
    ∀ᶠ Y : ℝ in atTop,
      0 < eta0 Y ∧ eta0 Y ≤ Real.exp (-6) := by
  have he := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  filter_upwards [poisson_mean_tendsto.eventually_ge_atTop 2, he] with Y hμ heY
  exact ⟨eta0_pos (by linarith), heY⟩

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Poisson model limit. -/
theorem kernel_first_moment_f {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y)) :
    Tendsto (fun Y =>
      ((arithToKernel (F Y)).Flambda (fun _ _ => 1) -
        (arithToKernel (F Y)).Qlambda (fun _ _ => 1)) /
          TameParameters.J C Y (1 / 2)) l (𝓝 0) := by
  simpa only [arith_to_kernel_flambda, arith_to_kernel_qlambda] using
    model_weighted_first_moment hf C hC1 hC (1 / 2)
      (by norm_num) (by norm_num) hl F hF

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), reused Poisson model limit. -/
theorem kernel_positive_pair_error_f {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (hex : Tendsto (excessF f) l (𝓝 0)) :
    Tendsto (fun Y => max 0
      (((arithToKernel (F Y)).P2 - (arithToKernel (F Y)).Qlambda (fun _ _ => 1)) /
        TameParameters.J C Y (1 / 2))) l (𝓝 0) := by
  simpa only [arith_to_kernel_p2, arith_to_kernel_qlambda] using
    positive_pair_error_f hf C hC1 hC hl F hF hex

/-- The existing general kernel theorem with all actual f-data.
Paper: thm:additive-shift (Theorem 4.1(ii)), reused Poisson model limit. -/
theorem window_error_f_tendsto {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop) (F : ∀ Y : ℝ, poissonField C Y)
    (hF : ∀ᶠ Y in l, isPoissonModel f C Y (F Y))
    (hex : Tendsto (excessF f) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (F Y))
      (fun _ => windowFamily (words Y (1 / 2))
        (TameParameters.x0 C Y) (ell Y) R)
      (fun _ _ => 1) (theta Y)) l (𝓝 0) := by
  refine window_error_tendsto_moments l
    (I := fun Y => TameParameters.I C Y (1 / 2)) (c := codegree C) (mStar := mStar)
    (fun Y => arithToKernel (F Y))
    (fun Y => arrayMultiplicity C Y (1 / 2) (goodClass C Y))
    1 R (1 / 2) 1 hR (by norm_num) (by exact_mod_cast hR) (by norm_num)
    (fun Y _ => windowFamily (words Y (1 / 2)) (TameParameters.x0 C Y) (ell Y) R)
    (fun _ _ _ => 1) eta0 theta
    (kernel_geometry_eventually hf.additive C hC hl F hF) ?_ ?_ ?_
    (kernel_reference_eventually f C hl F hF)
    (kernel_window_scheme_eventually f C hl F hF R hR) ?_ ?_
    ((poisson_incidence_cell_ratio C).mono_left hl)
    (kernel_codegree_budget_tendsto f C hC1 hl F hF)
    (kernel_s2_star_tendsto f C hC1 hl F hF)
    (kernel_first_moment_f hf.additive C hC1 hC hl F hF)
    (kernel_positive_pair_error_f hf C hC1 hC hl F hF hex)
  · exact (poisson_cell_pos C).filter_mono hl
  · exact (poisson_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.1)
  · exact (poisson_reference_parameter_eventually.filter_mono hl).mono (fun _ h => h.2)
  · exact Eventually.of_forall (fun _ _ _ => by norm_num)
  · exact Eventually.of_forall (fun _ _ _ => le_rfl)

/-- The required model existence and assumptions are established.
Paper: thm:additive-shift (Theorem 4.1(ii)), reused Poisson model limit.
-/
theorem model_window_f_from_excess {f : ℕ → ℕ} (hf : Class f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (hex : Tendsto (excessF f) l (𝓝 0))
    (R : ℕ) (hR : 0 < R) (theta : ℝ → Fin R → ℝ) :
    Tendsto (fun Y => windowErrorFamily (arithToKernel (poissonModelFamily f C Y))
      (fun _ => windowFamily (words Y (1 / 2))
        (TameParameters.x0 C Y) (ell Y) R)
      (fun _ _ => 1) (theta Y)) l (𝓝 0) :=
  window_error_f_tendsto hf C hC1 hC hl (poissonModelFamily f C)
    ((poisson_model_family_eventually f C).filter_mono hl) hex R hR theta

#print axioms kernel_first_moment_f
#print axioms kernel_positive_pair_error_f
#print axioms window_error_f_tendsto
#print axioms model_window_f_from_excess

end LambertDigits.Additive.Model.TameModel
