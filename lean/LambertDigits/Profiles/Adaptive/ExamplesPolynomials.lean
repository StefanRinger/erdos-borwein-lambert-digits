import LambertDigits.Profiles.Adaptive.ExamplesPolynomialAnalysis
import LambertDigits.Profiles.Adaptive.ExamplesPowers

/-! # Every nonconstant integer-valued polynomial, with either leading sign

Selected results from the smooth-profile analysis.
The current profile-class reflection handles the original signed sequence.
-/
noncomputable section
open Filter Real Polynomial
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). The paper's integer-valued requirement on the actual natural arguments.
-/
def IntegerValuedPolynomial (P : Polynomial ℝ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, (z : ℝ) = P.eval (n : ℝ)

def polynomialProfile (P : Polynomial ℝ) (n : ℕ) : ℤ := ⌊P.eval (n : ℝ)⌋

/-- Paper: cor:sqrt (Corollary 8.3(a)), integer-valued polynomial adapter. -/
theorem polynomialProfileEval {P : Polynomial ℝ} (hP : IntegerValuedPolynomial P)
    (n : ℕ) : (polynomialProfile P n : ℝ) = P.eval (n : ℝ) := by
  obtain ⟨z,hz⟩ := hP n
  rw [polynomialProfile, ← hz, Int.floor_intCast]

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). Exact eventual integer evaluation is a realization in Lemma.
-/
theorem polynomialIntegerRealization {P : Polynomial ℝ} {ψ : ℕ → ℤ}
    (hψ : ∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ)) :
    IntegerRealization (fun x => P.eval x) ψ := by
  filter_upwards [hψ] with n hn
  rw [← hn, Int.floor_intCast]

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). The positive-leading-coefficient polynomial supplies the actual K class
and its divergent spread; all finitely many unspecified integer values remain free.
-/
theorem polynomialProfileClassPositive (P : Polynomial ℝ) (hdeg : 0 < P.natDegree)
    (hlc : 0 < P.leadingCoeff) (ψ : ℕ → ℤ)
    (hψ : ∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ)) :
    ∃ (N : ℕ) (Γ : ℝ) (s : ℕ → ℝ),
      ProfileClass ψ N 1 Γ s ∧ SpreadDiverges s := by
  obtain ⟨N,G,hφ⟩ := polynomialSmooth P hdeg hlc
  obtain ⟨Nψ,_hN,hK⟩ := smoothFloorProfile hφ (polynomialIntegerRealization hψ)
  refine ⟨Nψ,G,(fun v : ℕ => deriv (fun x => P.eval x) (v : ℝ)),hK,?_⟩
  exact (smoothSpreadNatIffReal hφ).mpr (polynomialDerivativeSpread P hdeg hlc)

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). Both signs of the leading coefficient, using the original signed integer profile.
-/
theorem polynomialProfileClass (P : Polynomial ℝ) (hdeg : 0 < P.natDegree)
    (ψ : ℕ → ℤ)
    (hψ : ∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ)) :
    ∃ (N : ℕ) (Γ : ℝ) (s : ℕ → ℝ),
      ProfileClass ψ N 1 Γ s ∧ SpreadDiverges s := by
  have hP0 : P ≠ 0 := by
    intro hzero
    simpa [hzero] using hdeg
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  rcases lt_or_gt_of_ne hlc0 with hneg | hpos
  · have hdeg' : 0 < (-P).natDegree := by simpa only [Polynomial.natDegree_neg] using hdeg
    have hlc' : 0 < (-P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      exact neg_pos.mpr hneg
    have hψ' : ∀ᶠ n : ℕ in atTop, ((-ψ n : ℤ) : ℝ) = (-P).eval (n : ℝ) := by
      filter_upwards [hψ] with n hn
      simp only [Int.cast_neg, Polynomial.eval_neg, hn]
    obtain ⟨N,Γ,s,hK,hs⟩ := polynomialProfileClassPositive (-P) hdeg' hlc'
      (fun n => -ψ n) hψ'
    refine ⟨N,Γ,s,?_,hs⟩
    simpa only [neg_neg] using hK.neg
  · exact polynomialProfileClassPositive P hdeg hpos ψ hψ

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). Corollary, including negative leading coefficients and arbitrary
finitely many initial values of the integer profile. No bounded-spread assumption remains.
-/
theorem polynomialProfileNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Polynomial ℝ) (hdeg : 0 < P.natDegree) (ψ : ℕ → ℤ)
    (hψ : ∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ))
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) := by
  obtain ⟨N,Γ,s,hK,hs⟩ := polynomialProfileClass P hdeg ψ hψ
  exact hpositive f ψ N 1 Γ s B hf hK hB hs

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). The literal integer-valued polynomial, represented canonically by its floor.
-/
theorem integerValuedPolynomialNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Polynomial ℝ) (hP : IntegerValuedPolynomial P) (hdeg : 0 < P.natDegree)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f (polynomialProfile P)) :=
  polynomialProfileNormal hpositive hf P hdeg (polynomialProfile P)
    (Filter.Eventually.of_forall (polynomialProfileEval hP)) hB

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). In particular, every nonconstant polynomial with integer coefficients,
evaluated literally in the integers, gives a normal series.
-/
theorem integerCoefficientPolynomialNormal (hpositive : PositiveSpreadNormality)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Polynomial ℤ) (hdeg : 0 < P.natDegree) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (profileSeries B f (fun n : ℕ => P.eval (n : ℤ))) := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := by
    intro a b hab
    exact Int.cast_inj.mp hab
  have hdeg' : 0 < (P.map (Int.castRingHom ℝ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj]
    exact hdeg
  refine polynomialProfileNormal hpositive hf (P.map (Int.castRingHom ℝ)) hdeg'
    (fun n : ℕ => P.eval (n : ℤ)) ?_ hB
  exact Filter.Eventually.of_forall fun n => by
    simp only [Polynomial.eval_map, Polynomial.eval₂_at_natCast, Int.coe_castRingHom]

end LambertDigits.Profiles.Adaptive
