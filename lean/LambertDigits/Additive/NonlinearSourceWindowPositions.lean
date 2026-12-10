import LambertDigits.Additive.NonlinearWindowAverages
import LambertDigits.Additive.NonlinearWindows

/-! # Exact position transfer for the genuine nonlinear joint H-words -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace LambertDigits.Additive.Nonlinear
open PaperParameter

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
joint characteristic test of the original consecutive H-values. -/
def powerWindowTest (alpha : ℝ) (R : ℕ) (theta : Fin R → ℝ) (m : ℕ) : ℂ :=
  windowVectorTest theta (fun j => H (powerOmegaShift alpha) (m+(j.val+1)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all genuine
joint H-word Fourier tests have the same exact unit norm. -/
theorem powerWindowTestNorm (alpha : ℝ) (R : ℕ) (theta : Fin R → ℝ) (m : ℕ) :
    ‖powerWindowTest alpha R theta m‖=1 := norm_window_vector_test _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), exact
conversion of the original subtype sum to its unchanged finite mean. -/
theorem subtypeMeanC {A : Type*} (s : Finset A) (f : A → ℂ) :
    (∑a : s,f a.val)/(s.card : ℂ)=meanFinC s f := by
  rw [sum_coe_sort]
  rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), finite
weighted class averages commute exactly with any unchanged finite mean. -/
theorem weightedMeanExchangeC {A B : Type*} [Fintype A]
    (s : Finset B) (weight : A → ℂ) (f : A → B → ℂ) :
    (∑a,weight a*meanFinC s (f a))=
      meanFinC s (fun b => ∑a,weight a*f a b) := by
  unfold meanFinC
  simp_rw [←mul_div_assoc,←sum_div,mul_sum]
  rw [sum_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), each
actual conditional source-window mean is the literal full word/start mean. -/
theorem sourceWindowClassWordMean (alpha η Y : ℝ) (R : ℕ) (hR : 0 < R)
    (a : Fin (Q Y)) (theta : Fin R → ℝ) :
    meanFinC (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R)
      (fun v => sourceWindowChar alpha η Y a v theta)=
    meanFinC (words η Y) (fun d =>
      meanFinC (Ioc (margin alpha Y) (wordLength alpha Y-R)) (fun x =>
        meanFinC (ModelImport.probe (N Y) (Q Y) a) (fun n =>
          powerWindowTest alpha R theta (coverIndex d n+x)))) := by
  rw [meanFinC,mean_window_family _ _ _ R hR]
  simp_rw [sourceWindowCharAtPair]
  trans (∑d : {d // d∈words η Y},
    meanFinC (Ioc (margin alpha Y) (wordLength alpha Y-R)) (fun x =>
      meanFinC (ModelImport.probe (N Y) (Q Y) a) (fun n =>
        powerWindowTest alpha R theta (coverIndex d.val n+x))))/((words η Y).card : ℂ)
  · congr 1
    apply sum_congr rfl
    intro d hd
    simpa only [Nat.card_Ioc,powerWindowTest] using
      subtypeMeanC (Ioc (margin alpha Y) (wordLength alpha Y-R)) (fun x =>
        meanFinC (ModelImport.probe (N Y) (Q Y) a) (fun n =>
          powerWindowTest alpha R theta (coverIndex d.val n+x)))
  · exact subtypeMeanC (words η Y) (fun d =>
      meanFinC (Ioc (margin alpha Y) (wordLength alpha Y-R)) (fun x =>
        meanFinC (ModelImport.probe (N Y) (Q Y) a) (fun n =>
          powerWindowTest alpha R theta (coverIndex d n+x))))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), actual
source-window averaging is exactly the original AP average over all true
consecutive starts, without resampling or deleting any original class. -/
theorem sourceWindowMeanEqWordMean (alpha η Y : ℝ) (R : ℕ) (hR : 0 < R)
    (theta : Fin R → ℝ) :
    sourceWindowMean alpha η Y R theta=
      wordMeanC alpha η Y R (powerWindowTest alpha R theta) := by
  unfold sourceWindowMean
  simp_rw [sourceWindowClassWordMean alpha η Y R hR]
  rw [weightedMeanExchangeC]
  simp_rw [weightedMeanExchangeC]
  rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
unconditioned joint source-word mean has its exact absolute output-scale
comparison, simultaneously for every Fourier vector. -/
theorem sourceWindowPositionBound (alpha : ℝ) {η Y : ℝ} (hY : 1 ≤ Y)
    (hN : 2*(Q Y : ℝ) ≤ N Y) (hη : 0 < η) (hhalf : η ≤ 1/2)
    (R : ℕ) (hR : 0 < R) (hwide : margin alpha Y < wordLength alpha Y-R)
    (theta : Fin R → ℝ) :
    ‖sourceWindowMean alpha η Y R theta-
      LambertDigits.Digits.Laws.scaleMean (powerWindowTest alpha R theta) Y‖ ≤
        5*η+complexPositionError alpha Y := by
  rw [sourceWindowMeanEqWordMean alpha η Y R hR theta]
  exact wordMeanCPositionBound alpha hY hN hη hhalf R hwide _
    (fun n => (powerWindowTestNorm alpha R theta n).le)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all actual
complex position errors vanish uniformly in the Fourier vector, with the
fixed restricted-dilation cost kept explicit until its final choice. -/
theorem sourceWindowPositionsEventually {alpha : ℝ} (ha : 0 < alpha) (ha3 : alpha < 3)
    (R : ℕ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠY : ℝ in atTop,∀η : ℝ,0 < η → η ≤ 1/2 → ∀theta : Fin R → ℝ,
      ‖sourceWindowMean alpha η Y R theta-
        LambertDigits.Digits.Laws.scaleMean (powerWindowTest alpha R theta) Y‖ ≤ 5*η+ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_four_Q_le_N,
    windowWidthEventually ha ha3 R,
    (complexPositionErrorTendsto ha ha3).eventually (ge_mem_nhds hε)]
    with Y hY hN hwide herr η hη hhalf theta
  have hN2 : 2*(Q Y : ℝ) ≤ N Y := by have := Nat.cast_nonneg (Q Y) (α := ℝ); linarith
  have hx : margin alpha Y < wordLength alpha Y-R := by omega
  exact (sourceWindowPositionBound alpha hY hN2 hη hhalf R hR hx theta).trans
    (add_le_add le_rfl herr)

end LambertDigits.Additive.Nonlinear
