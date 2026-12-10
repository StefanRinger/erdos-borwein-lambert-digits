import LambertDigits.Additive.NonlinearWindowRestoration
import LambertDigits.Additive.NonlinearExteriorCellIdentity
import LambertDigits.Additive.NonlinearPairInstantiation
import LambertDigits.Additive.NonlinearReadLoss
import LambertDigits.Additive.NonlinearWindows

/-! # Genuine nonlinear source-window restoration with unchanged means -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Poisson.Hits
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal model-to-full-source error keeps the absolute value before
all unchanged initial-class and genuine consecutive-window means. -/
def windowSourceError (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (theta : Fin R→ℝ) : ℝ :=
  ∑a : Fin (PaperParameter.Q Y),(PaperParameter.Q Y : ℝ)⁻¹*
    ((∑v∈windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R,
      ‖(arithToKernel (field alpha η Y K)).windowChar a v theta-
        sourceWindowChar alpha η Y a v theta‖)/
      (windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R).card)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the exact actual source-window restoration cost has no hidden word,
candidate-offset or phase multiplicity factor. -/
def windowSourceRate (alpha η Y : ℝ) (R : ℕ) : ℝ :=
  2*(arithmeticFailureMass alpha Y+4/(scale Y)^4)+
    4*R*readDiscardIntensity alpha η Y+4*R*exteriorCellMean alpha η Y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original nonlinear source-window error is always nonnegative. -/
theorem windowSourceErrorNonneg (alpha η Y : ℝ) (K : Couplings alpha Y)
    (R : ℕ) (theta : Fin R→ℝ) : 0≤windowSourceError alpha η Y K R theta :=
  sum_nonneg (fun a _ => mul_nonneg (by positivity)
    (div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
all real nonlinear model/source identities and original means assemble
into the exact joint-window restoration estimate. -/
theorem windowSourceErrorAtScale (alpha η Y : ℝ) (hlam : 1≤scale Y)
    (hnu : 1≤PaperParameter.nu Y) (hupper : (PaperParameter.P Y : ℝ)≤PaperParameter.windowUpper Y)
    (K : Couplings alpha Y) (R : ℕ) (hR : 0<R) (hJ : 0<cellCount alpha η Y)
    (hwide : 2*R≤wordLength alpha Y-margin alpha Y) (theta : Fin R→ℝ) :
    windowSourceError alpha η Y K R theta≤windowSourceRate alpha η Y R := by
  let V := windowFamily (words η Y) (margin alpha Y) (wordLength alpha Y) R
  have hd : (1/2 : ℝ)*cellCount alpha η Y≤(V.card : ℝ) :=
    window_family_density _ _ _ _ hR hwide
  have hJr : (0 : ℝ)<cellCount alpha η Y := by exact_mod_cast hJ
  have hVr : (0 : ℝ)<V.card := lt_of_lt_of_le (by positivity : (0 : ℝ)<(1/2 : ℝ)*cellCount alpha η Y) hd
  have hV : 0<V.card := by exact_mod_cast hVr
  have hcoef : (2*(R : ℝ)/V.card)≤4*R/cellCount alpha η Y := by
    apply (div_le_div_iff₀ hVr hJr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ)≤4*R)]
  let E := fun a : Fin (PaperParameter.Q Y) =>
    classesMean (PaperParameter.N Y) (PaperParameter.Q Y) a.val
      (fun n => if arithmeticFailure alpha Y n then (1 : ℝ) else 0)
  let X := fun a : Fin (PaperParameter.Q Y) =>
    classesMean (PaperParameter.N Y) (PaperParameter.Q Y) a.val
      (fun n => ((nonlinearExteriorCells (powerOmegaShift alpha) (words η Y)
        (margin alpha Y) (wordLength alpha Y) (readLength alpha Y) n).card : ℝ))
  let p := fun _a : Fin (PaperParameter.Q Y) => (PaperParameter.Q Y : ℝ)⁻¹
  have hp : (∑a,p a)=1 := by
    simp only [p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (PaperParameter.Q_pos Y).ne')
  have hclass (a : Fin (PaperParameter.Q Y)) :
      (∑v∈V,‖(arithToKernel (field alpha η Y K)).windowChar a v theta-
        sourceWindowChar alpha η Y a v theta‖)/V.card≤
      2*(E a+4/(scale Y)^4)+(4*R/cellCount alpha η Y)*(readDiscardSum alpha η Y a+X a) := by
    have hh := nonlinearClassWindowRestoration (powerValue alpha)
      (PaperParameter.w Y) (PaperParameter.Q Y) (PaperParameter.P Y)
      (PaperParameter.windowUpper Y) (words η Y) (offsets alpha Y)
      (PaperParameter.meanPrimes Y) (windowColorBound Y)
      (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
      (PaperParameter.Q_pos Y) a (readMask alpha η Y a) (K a)
      (arithmeticFailure alpha Y) (fun _ hd => dilations_pos hd)
      (fun _ hd => dilationDividesModulus hlam hnu (dilations_pos hd) (dilations_le hd))
      (fun p hp hpQ => PaperParameter.prime_dvd_Q_le_P Y hp hpQ) hupper (windowPrimesIff Y)
      (fun _ hna hgood t hr => arithmeticGoodAtReadOffset hna hgood t hr)
      (fun d hd j hj => sourceOffsetMem alpha η Y hd (mem_Icc.mp hj).2 a.val)
      R hR hV theta
    have hDX : 0≤readDiscardSum alpha η Y a+X a := by
      apply add_nonneg
      · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
      · exact classes_mean_nonneg fun _ _ => Nat.cast_nonneg _
    unfold field
    simp_rw [nonlinearFieldWindowChar]
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef hDX))
  calc
    _ ≤ ∑a,p a*(2*(E a+4/(scale Y)^4)+
        (4*R/cellCount alpha η Y)*(readDiscardSum alpha η Y a+X a)) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hclass a) (by positivity))
    _ = ∑a,(2*(p a*E a)+(2*(4/(scale Y)^4))*p a+
        (4*R/cellCount alpha η Y)*(p a*readDiscardSum alpha η Y a)+
        (4*R/cellCount alpha η Y)*(p a*X a)) := by
      apply sum_congr rfl
      intro a ha
      ring
    _ = _ := by
      simp only [sum_add_distrib,←mul_sum,hp,mul_one]
      change 2*(∑a,(PaperParameter.Q Y : ℝ)⁻¹*E a)+2*(4/(scale Y)^4)+
        (4*R/cellCount alpha η Y)*readDiscardMean alpha η Y+
        (4*R/cellCount alpha η Y)*(∑a,(PaperParameter.Q Y : ℝ)⁻¹*X a)=_
      dsimp only [E,X]
      rw [originalClassMixtureEq]
      unfold windowSourceRate arithmeticFailureMass readDiscardIntensity
      rw [←exteriorCellsMeanEq]
      ring

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.windowSourceErrorAtScale
