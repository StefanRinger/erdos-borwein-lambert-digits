import LambertDigits.Additive.NonlinearSourceWindowGeometry
import LambertDigits.Additive.NonlinearParameters
import LambertDigits.Poisson.Hits.ComplexMean

/-! # Actual source joint-window means with unchanged AP weights -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Poisson.Hits LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal conditional joint H-word characteristic function of the
original arithmetic progression source. -/
def sourceWindowChar (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y)) {R : ℕ}
    (v : Fin R→Fin (cellCount alpha η Y)) (theta : Fin R→ℝ) : ℂ :=
  meanFinC (probe (PaperParameter.N Y) (PaperParameter.Q Y) a)
    (fun n => windowVectorTest theta (fun j =>
      nonlinearFullCount (powerOmegaShift alpha) (words η Y)
        (margin alpha Y) (wordLength alpha Y) n (v j)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the absolute genuine source error retains its norm before all class,
window and dilation averages. -/
def sourceWindowPoissonError (alpha η Y : ℝ) (R : ℕ) (theta : Fin R→ℝ) : ℝ :=
  ∑a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹*
    ((∑v∈windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R,
      ‖sourceWindowChar alpha η Y a v theta-LambertDigits.Digits.Laws.poissonMinus R theta‖)/
      (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R).card)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the genuine unconditioned joint source-window test uses precisely the
original uniform class weights and every original consecutive window. -/
def sourceWindowMean (alpha η Y : ℝ) (R : ℕ) (theta : Fin R→ℝ) : ℂ :=
  ∑a : Fin (PaperParameter.Q Y),((PaperParameter.Q Y : ℝ)⁻¹ : ℂ)*
    meanFinC (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R)
      (fun v => sourceWindowChar alpha η Y a v theta)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal source start is ceil(n/d)+x with x in (margin,ell−R],
before the common consecutive offsets 1 through R. -/
theorem sourceWindowCharAtPair (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y))
    (R : ℕ) (theta : Fin R→ℝ) (d : {d // d∈words η Y})
    (x : {x // x∈Ioc (margin alpha Y) (wordLength alpha Y-R)}) :
    sourceWindowChar alpha η Y a
      (windowFromPair (words η Y) (margin alpha Y) (wordLength alpha Y) R d x) theta=
      meanFinC (probe (PaperParameter.N Y) (PaperParameter.Q Y) a) (fun n =>
        windowVectorTest theta (fun j => H (powerOmegaShift alpha)
          (coverIndex d.val n+x.val+(j.val+1)))) := by
  unfold sourceWindowChar
  simp_rw [nonlinearFullCountWindow]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal absolute genuine source-window error is nonnegative. -/
theorem sourceWindowPoissonErrorNonneg (alpha η Y : ℝ) (R : ℕ) (theta : Fin R→ℝ) :
    0≤sourceWindowPoissonError alpha η Y R theta :=
  sum_nonneg (fun a _ => mul_nonneg (by positivity)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)))

end LambertDigits.Additive.Nonlinear
