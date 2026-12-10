import LambertDigits.Additive.NonlinearPositions
import LambertDigits.Additive.NonlinearSourceWindowDefinitions
import LambertDigits.Poisson.Hits.PositionsComplex
import LambertDigits.Digits.Laws.Undilation

/-! # Absolute complex position errors for the genuine nonlinear words -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the complex
test mean under the original uniform class choice and its actual AP source. -/
def classMeanC (N : ℝ) (Q : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑a : Fin Q,((Q : ℝ)⁻¹ : ℂ)*meanFinC (ModelImport.probe N Q a) f

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), original
complex class averaging has exactly the true original source point masses. -/
theorem classMeanCEqPointMass (N : ℝ) {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℂ) :
    classMeanC N Q f=∑n∈sample N,(pointMass N Q n : ℂ)*f n := by
  have hr (a : ℕ → ℝ) :
      (∑s : Fin Q,(Q : ℝ)⁻¹*classesMean N Q s.val a)=
        ∑n∈sample N,pointMass N Q n*a n := by
    rw [sum_point_mass_mul hQ,←mul_sum]
    unfold samplesMean
    rw [Fin.sum_univ_eq_sum_range (fun s => classesMean N Q s a)]
    simp only [one_div]
  apply Complex.ext
  · simpa [classMeanC,meanFinC,ModelImport.probe,classesMean,Complex.mul_re] using hr (fun n => (f n).re)
  · simpa [classMeanC,meanFinC,ModelImport.probe,classesMean,Complex.mul_im] using hr (fun n => (f n).im)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), each actual
source position keeps the established absolute complex AP and shift error. -/
theorem classShiftPositionBound {Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2*(Q Y : ℝ) ≤ N Y) {d : ℕ} (hd : 0 < d) (hdD : d ≤ D Y)
    (x : ℕ) (f : ℕ → ℂ) (hf : ∀n,‖f n‖ ≤ 1) :
    ‖classMeanC (N Y) (Q Y) (fun n => f (coverIndex d n+x))-
      LambertDigits.Digits.Laws.scaleMean f (N Y/d)‖ ≤
        8*((Q Y : ℝ)+D Y)/N Y+(1+2*x)/Y := by
  rw [classMeanCEqPointMass _ (Q_pos Y)]
  simpa only [sample_eq_sample,total_weight_eq_point_mass] using
    norm_sampleShift_sub_scaleMean_le f hf hY hN hd hdD x

end LambertDigits.Additive.Nonlinear
