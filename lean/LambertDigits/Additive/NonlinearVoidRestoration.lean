import LambertDigits.Additive.NonlinearVoidSources
import LambertDigits.Additive.NonlinearPairInstantiation
import LambertDigits.Additive.NonlinearReadLossRates
import LambertDigits.Additive.NonlinearModelVoid

/-! # True all-scale nonlinear void restoration on the original AP sample -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
nonlinear void is averaged under the unchanged original uniform classes. -/
theorem nonlinearFieldVoidMean (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀p∈primes,omega p ≤ 1)
    (x₀ ell L Q : ℕ) (hQ : 0<Q) {N ξ : ℝ}
    (K : ∀a : Fin Q,ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (read : Fin Q → ℕ → Prop) :
    (nonlinearOmegaField transform cap upper ds T primes hC x₀ ell L Q hQ K read).empty=
      (1/(Q : ℝ))*∑a : Fin Q,(K a).law.mean (fun nz =>
        emptyProportion (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val (read a) nz)) := by
  rw [ReadField.empty_eq_weighted,mul_sum]
  apply sum_congr rfl
  intro a ha
  change (Q : ℝ)⁻¹*_=(1/(Q : ℝ))*_
  rw [one_div]
  congr 1
  exact nonlinearFieldExpectation transform cap upper ds T primes hC x₀ ell L Q hQ K read a emptyProportion

namespace Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
inner nonlinear void averaged on the original two-stage arithmetic sample. -/
def innerVoidSampleMean (alpha η Y : ℝ) : ℝ :=
  samplesMean (N Y) (Q Y) (fun n =>
    nonlinearInnerVoidMean (powerOmegaShift alpha) (words η Y)
      (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) n)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
three source-recovery costs preserve their exact original normalizations. -/
def voidRestorationError (alpha η Y : ℝ) : ℝ :=
  readDiscardIntensity alpha η Y+arithmeticFailureMass alpha Y+4/(scale Y)^4

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the real
field void restores to the original source void with only the proved
deleted-read mass, the genuine arithmetic failure, and one coupling error. -/
theorem fieldVoidRestorationAtScale (alpha η Y : ℝ) (hlam : 1 ≤ scale Y)
    (hnu : 1 ≤ nu Y) (hupper : (P Y : ℝ) ≤ windowUpper Y) (K : Couplings alpha Y) :
    (field alpha η Y K).empty ≤ innerVoidSampleMean alpha η Y+voidRestorationError alpha η Y := by
  have hclass (a : Fin (Q Y)) := nonlinearVoidClassRestoration (powerValue alpha)
    (w Y) (Q Y) (P Y) (windowUpper Y) (words η Y) (offsets alpha Y)
    (meanPrimes Y) (windowColorBound Y) (margin alpha Y) (wordLength alpha Y)
    (readLength alpha Y) (Q_pos Y) a (readMask alpha η Y a) (K a)
    (arithmeticFailure alpha Y) (fun _ hd => dilations_pos hd)
    (fun _ hd => dilationDividesModulus hlam hnu (dilations_pos hd) (dilations_le hd))
    (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ) hupper (windowPrimesIff Y)
    (fun _ hna hgood t hr => arithmeticGoodAtReadOffset hna hgood t hr)
    (fun d hd j hj => sourceOffsetMem alpha η Y hd (mem_Icc.mp hj).2 a.val)
  have havg (f : ℕ → ℝ) :
      (1/(Q Y : ℝ))*∑a : Fin (Q Y),classesMean (N Y) (Q Y) a.val f=
        samplesMean (N Y) (Q Y) f := by
    rw [Fin.sum_univ_eq_sum_range (fun a => classesMean (N Y) (Q Y) a f)]
    rfl
  have hconst : (1/(Q Y : ℝ))*∑_a : Fin (Q Y),(4/(scale Y)^4)=4/(scale Y)^4 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hQr : (Q Y : ℝ)≠0 := by exact_mod_cast (Q_pos Y).ne'
    field_simp
  unfold field
  rw [nonlinearFieldVoidMean]
  calc
    _  ≤  (1/(Q Y : ℝ))*∑a : Fin (Q Y),
        (classesMean (N Y) (Q Y) a.val (fun n =>
          nonlinearInnerVoidMean (powerOmegaShift alpha) (words η Y)
            (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) n)+
          readDiscardSum alpha η Y a/(cellCount alpha η Y : ℝ)+
          classesMean (N Y) (Q Y) a.val (fun n => if arithmeticFailure alpha Y n then (1 : ℝ) else 0)+
          4/(scale Y)^4) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => hclass a)) (by positivity)
    _ = _ := by
      simp only [sum_add_distrib,mul_add]
      rw [havg,havg,hconst]
      unfold innerVoidSampleMean voidRestorationError arithmeticFailureMass
        readDiscardIntensity readDiscardMean
      simp_rw [←mul_sum,←sum_div]
      simp only [one_div]
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
finite source-recovery hypothesis holds on all sufficiently large real scales. -/
theorem fieldVoidRestorationEventually (alpha η : ℝ) :
    ∀ᶠY : ℝ in atTop,∀K : Couplings alpha Y,
      (field alpha η Y K).empty ≤ innerVoidSampleMean alpha η Y+voidRestorationError alpha η Y := by
  filter_upwards [scaleTendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper] with Y hlam hnu hupper K
  exact fieldVoidRestorationAtScale alpha η Y hlam hnu hupper K

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all actual
source-recovery costs vanish without a correlation input. -/
theorem voidRestorationErrorTendsto {alpha η : ℝ} (ha : 0<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hhalf : η ≤ 1/2) :
    Tendsto (voidRestorationError alpha η) atTop (𝓝 0) := by
  have hc := ((tendsto_pow_atTop (by decide : (4 : ℕ)≠0)).comp scaleTendsto).const_div_atTop (4 : ℝ)
  have h := ((readDiscardIntensityTendsto ha ha3 hη hhalf).add
    (arithmeticFailureMassTendsto ha ha3)).add hc
  change Tendsto (fun Y => readDiscardIntensity alpha η Y+arithmeticFailureMass alpha Y+4/(scale Y)^4) atTop (𝓝 0)
  simpa only [Function.comp_def,zero_add] using h

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
inner arithmetic source void has the all-scale universal lower bound;
every model, source and error input is discharged, without AS. -/
theorem innerVoidLowerEventually {alpha η : ℝ} (ha : 1/2<alpha) (ha3 : alpha<3)
    (hη : 0<η) (hhalf : η ≤ 1/2) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠY : ℝ in atTop,Real.exp (-1)-ε ≤ innerVoidSampleMean alpha η Y := by
  have ha0 : 0<alpha := by linarith
  filter_upwards [fieldVoidEventually ha ha3 hη hhalf (ε/2) (by positivity),
    fieldVoidRestorationEventually alpha η,couplingExistsEventually ha0 ha3,
    (voidRestorationErrorTendsto ha0 ha3 hη hhalf).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ)<ε/2))] with Y hvoid hsource hK herr
  obtain ⟨K⟩ := hK
  have hv := hvoid K
  have hs := hsource K
  linarith

end Nonlinear
end LambertDigits.Additive

#print axioms LambertDigits.Additive.Nonlinear.innerVoidLowerEventually
