import LambertDigits.Additive.NonlinearWindows
import LambertDigits.Additive.NonlinearWindowCriterion
import LambertDigits.Additive.NonlinearFieldNormalization

/-! # The actual nonlinear joint-window Poisson approximation -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the absolute conditional characteristic error is averaged over the
unchanged initial classes and all genuine consecutive windows. -/
def windowPoissonError (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (theta : Fin R → ℝ) : ℝ :=
  windowErrorFamily (arithToKernel (field alpha η Y K))
    (fun _ => windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R)
    (fun _ _ => 1) theta

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual absolute joint-window error is nonnegative. -/
theorem windowPoissonErrorNonneg (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (theta : Fin R → ℝ) : 0≤windowPoissonError alpha η Y K R theta :=
  window_error_family_nonneg _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
all geometry, entropy, nonlinear atom and anti-pinning inputs are
discharged for the literal field. The same scale threshold covers every
coupling and every R-dimensional Fourier vector. -/
theorem fieldWindowPoissonEventually {alpha η : ℝ} (ha : 1/2<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hηhalf : η≤1/2)
    (R : ℕ) (hR : 0<R) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,
      |(field alpha η Y K).b-1|≤δ →
      max 0 ((field alpha η Y K).Ptwo/cellCount alpha η Y-1)≤δ →
      ∀ theta : Fin R → ℝ,windowPoissonError alpha η Y K R theta≤ε := by
  have ha0 : 0<alpha := by linarith
  obtain ⟨A,hA,hbudget⟩ := fieldNormalizedBudgetEventually ha0 ha3 hη hηhalf
  obtain ⟨δ,hδ,Y₀,hkernel⟩ := windowCriterion ha R hR A 2 hA.le (by norm_num) ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hbudget,eventually_ge_atTop Y₀,
    fieldAtomsEventually ha0 η,scaleTendsto.eventually_ge_atTop 1,
    PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    marginLtWordLengthEventually ha0 ha3,windowWidthEventually ha0 ha3 R,
    (incidenceRatioTendsto ha0 ha3 hη (by linarith)).eventually
      (ge_mem_nhds (by norm_num : (1 : ℝ)<2))]
    with Y hK hY hq hlambda hnu hx hwide hI K hb hp theta
  have hJ := cellCountPositive hη (by linarith) hx
  have hcuts := fieldCutoffBounds (show 0≤PaperParameter.nu Y by linarith)
  exact hkernel Y hY (field alpha η Y K) (incidenceCount alpha η Y)
    ((PaperArray.smallBudget Y+1)^2) (PaperArray.mStar Y)
    (fieldMultiplicity alpha η Y) (fieldGeometryAtScale alpha hηhalf hlambda hnu K)
    hJ hI hcuts.2 hcuts.1 (hK K) (hq K) hb hp
    (fieldWindowSchema alpha η Y K R hR hwide) theta

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual first moment and the actual positive pair excess imply the
joint Poisson characteristic law, with one threshold for every Fourier
vector and every coupling. No target-law assumption is used. -/
theorem fieldWindowPoissonUniformOfMoments {alpha η : ℝ} (ha : 1/2<alpha)
    (ha3 : alpha<3) (hη : 0<η) (hηhalf : η≤1/2)
    (hfirst : ∀ δ : ℝ,0<δ → ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,
      |(field alpha η Y K).b-1|≤δ)
    (hpair : ∀ δ : ℝ,0<δ → ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,
      max 0 ((field alpha η Y K).Ptwo/cellCount alpha η Y-1)≤δ)
    (R : ℕ) (hR : 0<R) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀ K : Couplings alpha Y,
      ∀ theta : Fin R → ℝ,windowPoissonError alpha η Y K R theta≤ε := by
  obtain ⟨δ,hδ,hkernel⟩ := fieldWindowPoissonEventually ha ha3 hη hηhalf R hR ε hε
  filter_upwards [hkernel,hfirst δ hδ,hpair δ hδ] with Y hK hb hp K theta
  exact hK K (hb K) (hp K) theta

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.fieldWindowPoissonEventually
#print axioms LambertDigits.Additive.Nonlinear.fieldWindowPoissonUniformOfMoments
