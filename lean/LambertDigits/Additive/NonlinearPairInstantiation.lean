import LambertDigits.Additive.NonlinearPairExpectation
import LambertDigits.Additive.NonlinearArithmeticExceptionRates
import LambertDigits.Additive.NonlinearField

/-! # The pair-source comparison for the actual nonlinear field

Every local arithmetic premise is discharged by the true read mask and
the already measured square/rest exceptions on the original source.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive.Nonlinear
open PaperParameter
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
middle-prime set is exactly the open/closed original model window. -/
theorem windowPrimesIff (Y : ℝ) (p : ℕ) :
    p∈meanPrimes Y ↔ p.Prime ∧ P Y<p ∧ (p : ℝ)≤windowUpper Y := by
  simp only [meanPrimes,mem_filter,Nat.mem_primesLE,
    Nat.le_floor_iff (show 0≤windowUpper Y from (exp_pos _).le)]
  tauto

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the genuine
read mask and original square/rest exceptions discharge all local source
comparison fields, including the true initial saturation condition. -/
theorem arithmeticGoodAtReadOffset {alpha η Y : ℝ} {a : Fin (Q Y)} {n : ℕ}
    (hna : Nat.ModEq (Q Y) n a.val) (hgood : ¬arithmeticFailure alpha Y n)
    (t : Offset (offsets alpha Y)) (hread : readMask alpha η Y a t.val) :
    coloredArithmeticGood omega 1 (w Y) (Q Y) (P Y) (windowUpper Y) n t.val := by
  refine ⟨?_,?_,?_⟩
  · intro p hp hP
    exact smallValuationAtOffset hread.1.1 hna t.property hp hP
  · intro p hp hP
    exact noLargeSquareAtOffset (fun h => hgood (Or.inl h)) t.property hp hP
  · rw [one_mul,omegaLargePrimeCountEq]
    exact restCapAtOffset (fun h => hgood (Or.inr h)) t.property

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear field pair mean is bounded by the original ordered source pairs
and the genuine single common arithmetic/coupling failure. -/
theorem fieldPairLeSourcesAtScale (alpha η Y : ℝ) (hlam : 1≤scale Y)
    (hnu : 1≤nu Y) (hupper : (P Y : ℝ)≤windowUpper Y) (K : Couplings alpha Y) :
    (field alpha η Y K).Ptwo≤
      samplesMean (N Y) (Q Y) (fun n => ∑d∈words η Y,
        ((orderedSourcePairs (powerOmegaShift alpha)
          (Ioc (coverIndex d n) (coverIndex d n+readLength alpha Y))).card : ℝ))+
      (readLength alpha Y : ℝ)*(incidenceCount alpha η Y : ℝ)*
        (arithmeticFailureMass alpha Y+4/(scale Y)^4) := by
  have hh := nonlinearFieldPairLeSources (powerValue alpha) (w Y) (Q Y) (P Y)
    (windowUpper Y) (words η Y) (offsets alpha Y) (meanPrimes Y)
    (windowColorBound Y) (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
    (Q_pos Y) (readMask alpha η Y) K (arithmeticFailure alpha Y)
    (fun _ hd => dilations_pos hd)
    (fun _ hd => dilationDividesModulus hlam hnu (dilations_pos hd) (dilations_le hd))
    (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ) hupper (windowPrimesIff Y)
    (fun _ _ hna hgood t hread => arithmeticGoodAtReadOffset hna hgood t hread)
  have hf : (fun m => powerValue alpha (omega m))=powerOmegaShift alpha := rfl
  rw [hf] at hh
  simpa only [field,incidenceCount,Nat.cast_mul,arithmeticFailureMass] using hh

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), all local
source-comparison hypotheses are discharged uniformly for every genuine
coupling at every sufficiently large real output scale. -/
theorem fieldPairLeSourcesEventually (alpha η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,∀K : Couplings alpha Y,
      (field alpha η Y K).Ptwo≤
      samplesMean (N Y) (Q Y) (fun n => ∑d∈words η Y,
        ((orderedSourcePairs (powerOmegaShift alpha)
          (Ioc (coverIndex d n) (coverIndex d n+readLength alpha Y))).card : ℝ))+
      (readLength alpha Y : ℝ)*(incidenceCount alpha η Y : ℝ)*
        (arithmeticFailureMass alpha Y+4/(scale Y)^4) := by
  filter_upwards [scaleTendsto.eventually_ge_atTop 1,nu_tendsto.eventually_ge_atTop 1,
    eventually_p_le_window_upper] with Y hlam hnu hupper
  exact fieldPairLeSourcesAtScale alpha η Y hlam hnu hupper

end LambertDigits.Additive.Nonlinear

#print axioms LambertDigits.Additive.Nonlinear.fieldPairLeSourcesEventually
