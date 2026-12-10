import LambertDigits.Additive.NonlinearWindowSourceMeans
import LambertDigits.Additive.NonlinearExteriorRates
import LambertDigits.Additive.NonlinearJointWindows

/-! # Closed genuine source joint-window laws for floor(Omega^alpha) -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
all actual joint source-window recovery costs vanish on every real scale. -/
theorem windowSourceRateTendsto {alpha η : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hhalf : η≤1/2) (R : ℕ) :
    Tendsto (fun Y => windowSourceRate alpha η Y R) atTop (𝓝 0) := by
  have hc := ((tendsto_pow_atTop (by decide : (4 : ℕ)≠0)).comp scaleTendsto).const_div_atTop (4 : ℝ)
  have h := (((arithmeticFailureMassTendsto ha ha3).add hc).const_mul 2).add
    ((readDiscardIntensityTendsto ha ha3 hη hhalf).const_mul (4*(R : ℝ)))
  simpa only [windowSourceRate,Function.comp_def,mul_zero,add_zero] using
    h.add ((exteriorCellMeanTendsto ha ha3 hη hhalf).const_mul (4*(R : ℝ)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the complete actual source-window transfer holds uniformly in every
original coupling and every common Fourier vector on all large scales. -/
theorem windowSourceErrorEventually {alpha η : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hhalf : η≤1/2) (R : ℕ) (hR : 0<R) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,∀theta : Fin R→ℝ,
      windowSourceError alpha η Y K R theta≤windowSourceRate alpha η Y R := by
  filter_upwards [scaleTendsto.eventually_ge_atTop 1,
    PaperParameter.nu_tendsto.eventually_ge_atTop 1,
    PaperParameter.eventually_p_le_window_upper,marginLtWordLengthEventually ha ha3,
    windowWidthEventually ha ha3 R] with Y hlam hnu hupper hx hwide K theta
  exact windowSourceErrorAtScale alpha η Y hlam hnu hupper K R hR
    (cellCountPositive hη (by linarith) hx) hwide theta

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exact weighted triangle retains the conditional absolute errors
before every original window and initial-class average. -/
theorem sourceWindowPoissonErrorLe (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (theta : Fin R→ℝ) :
    sourceWindowPoissonError alpha η Y R theta≤
      windowSourceError alpha η Y K R theta+windowPoissonError alpha η Y K R theta := by
  unfold sourceWindowPoissonError windowSourceError windowPoissonError windowErrorFamily
  simp_rw [kernel_poisson_one_eq]
  change (∑a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹*
    ((∑v∈windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R,
      ‖sourceWindowChar alpha η Y a v theta-LambertDigits.Digits.Laws.poissonMinus R theta‖)/_))≤_
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro a ha
  change (PaperParameter.Q Y : ℝ)⁻¹*(_/_)≤
    (PaperParameter.Q Y : ℝ)⁻¹*(_/_)+(PaperParameter.Q Y : ℝ)⁻¹*(_/_)
  rw [←mul_add,←add_div]
  erw [←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro v hv
  have hh := norm_sub_le_norm_sub_add_norm_sub
    (sourceWindowChar alpha η Y a v theta)
    ((arithToKernel (field alpha η Y K)).windowChar a v theta)
    (LambertDigits.Digits.Laws.poissonMinus R theta)
  rwa [norm_sub_rev (sourceWindowChar alpha η Y a v theta)
    ((arithToKernel (field alpha η Y K)).windowChar a v theta)] at hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the genuine complete arithmetic source has the joint Pois(1) product
characteristic law, uniformly in every fixed-dimensional Fourier vector;
all coupling, arithmetic, deletion and exterior inputs are discharged. -/
theorem sourceWindowPoissonErrorUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha η : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (hη : 0<η) (hhalf : η≤1/2)
    (R : ℕ) (hR : 0<R) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀theta : Fin R→ℝ,sourceWindowPoissonError alpha η Y R theta≤ε := by
  have ha0 : 0<alpha := by linarith
  filter_upwards [fieldJointWindowsEventually hAS ha ha3 hη hhalf R hR (ε/2) (by positivity),
    windowSourceErrorEventually ha0 ha3 hη hhalf R hR,
    couplingExistsEventually ha0 ha3,
    (windowSourceRateTendsto ha0 ha3 hη hhalf R).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ)<ε/2))] with Y hmodel hsource hK herr theta
  obtain ⟨K⟩ := hK
  exact (sourceWindowPoissonErrorLe alpha η Y K R theta).trans
    ((add_le_add ((hsource K theta).trans herr) (hmodel K theta)).trans_eq (by ring))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the unconditioned original source-window mean is bounded by its stronger
absolute conditional characteristic error, with no resampling. -/
theorem sourceWindowMeanErrorLe (alpha η Y : ℝ) (R : ℕ)
    (hV : (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R).Nonempty)
    (theta : Fin R→ℝ) :
    ‖sourceWindowMean alpha η Y R theta-LambertDigits.Digits.Laws.poissonMinus R theta‖≤
      sourceWindowPoissonError alpha η Y R theta := by
  have hp : (∑_a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹)=1 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (PaperParameter.Q_pos Y).ne')
  have hh := norm_weighted_mean_sub_le
    (fun _a : Fin (PaperParameter.Q Y) => (PaperParameter.Q Y : ℝ)⁻¹)
    (fun _ => by positivity) hp
    (fun a => meanFinC (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R)
      (fun v => sourceWindowChar alpha η Y a v theta)) (LambertDigits.Digits.Laws.poissonMinus R theta)
  simpa only [sourceWindowMean,sourceWindowPoissonError,Complex.ofReal_inv] using
    hh.trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (norm_mean_fin_c_sub_le _ hV _ _) (by positivity))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the genuine original source joint-word mean converges uniformly in
every Fourier vector, ready for the literal arithmetic position transfer. -/
theorem sourceWindowMeanUniform (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) {alpha η : ℝ}
    (ha : 1/2<alpha) (ha3 : alpha<3) (hη : 0<η) (hhalf : η≤1/2)
    (R : ℕ) (hR : 0<R) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ Y : ℝ in atTop,∀theta : Fin R→ℝ,
      ‖sourceWindowMean alpha η Y R theta-LambertDigits.Digits.Laws.poissonMinus R theta‖≤ε := by
  have ha0 : 0<alpha := by linarith
  filter_upwards [sourceWindowPoissonErrorUniform hAS ha ha3 hη hhalf R hR ε hε,
    marginLtWordLengthEventually ha0 ha3,windowWidthEventually ha0 ha3 R]
    with Y hsource hx hwide theta
  have hJ : (0 : ℝ)<cellCount alpha η Y := by
    exact_mod_cast cellCountPositive hη (show η≤1 by linarith) hx
  have hd := window_family_density (words η Y) (margin alpha Y) (wordLength alpha Y) R hR hwide
  have hV : (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R).Nonempty :=
    card_pos.mp (by exact_mod_cast (lt_of_lt_of_le
      (by positivity : (0 : ℝ)<(1/2 : ℝ)*cellCount alpha η Y) hd))
  exact (sourceWindowMeanErrorLe alpha η Y R hV theta).trans (hsource theta)

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.sourceWindowPoissonErrorUniform
#print axioms LambertDigits.Additive.Nonlinear.sourceWindowMeanUniform
