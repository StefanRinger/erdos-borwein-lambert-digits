import LambertDigits.Additive.PowerPairExpansion
import LambertDigits.Additive.PowerPoissonMatching
import LambertDigits.Additive.PositivePoissonMass

/-! # The complete independent-Poisson ordered pair sum -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
ordered independent-Poisson model on the exact paper exponent cutoff. -/
def powerPairPoisson (alpha X u : ℝ) : ℂ :=
  2*∑kl∈powerExponentPairs alpha (Nonlinear.exponentCap alpha X),
    singlePoissonKernelMass (mean (twoShiftPrimeWindow X u)) (L₀ X) kl.1*
      singlePoissonKernelMass (mean (twoShiftPrimeWindow X u)) (L₀ X) kl.2

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), both the
positive half-line mass and the omitted matching-fibre contribution are
evaluated under the actual common window mean. The ordered limit is one. -/
theorem powerPairPoissonUniform {alpha : ℝ} (ha : 1/2<alpha) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀u∈Set.Icc (sqrt X) X,
      ‖powerPairPoisson alpha X u-1‖≤ε := by
  let δ := min 1 (ε/8)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδε : δ≤ε/8 := min_le_right _ _
  have hmatch := lambda_tendsto.eventually
    (powerPoissonMatchingPaperCutoffUniform ha (ε/2) (by positivity))
  filter_upwards [singlePoissonPositiveMassUniform ha δ hδ,hmatch,
    twoSiteMeanEventuallyBounds,L₀_tendsto.eventually_ge_atTop 1]
    with X hmass hmatching hmean hL
  intro u hu
  let K := Nonlinear.exponentCap alpha X
  let p := singlePoissonKernelMass (mean (twoShiftPrimeWindow X u)) (L₀ X)
  let s : ℂ := ∑k∈range (K+1),p k
  have hs : ‖s-1‖≤δ := hmass u hu
  have hm : ‖powerMatchingSum alpha K p‖≤ε/2 :=
    hmatching _ (hmean u hu).1 _ hL
  have hsn : ‖s‖≤δ+1 := by
    have hh := (norm_le_norm_sub_add s 1).trans (add_le_add hs le_rfl)
    simpa using hh
  have hplus : ‖s+1‖≤δ+2 := (norm_add_le s 1).trans (by norm_num; linarith)
  have hsquare : ‖s^2-1‖≤3*δ := by
    rw [show s^2-1=(s-1)*(s+1) by ring,norm_mul]
    have hh := mul_le_mul hs hplus (norm_nonneg _) hδ.le
    exact hh.trans (by nlinarith)
  have he : powerPairPoisson alpha X u=s^2-powerMatchingSum alpha K p :=
    powerPairProductIdentity alpha K p
  rw [he]
  have halg : s^2-powerMatchingSum alpha K p-1=(s^2-1)-powerMatchingSum alpha K p := by ring
  rw [halg]
  exact (norm_sub_le _ _).trans ((add_le_add hsquare hm).trans (by linarith))

end LambertDigits.Additive
