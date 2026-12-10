import LambertDigits.Profiles.Adaptive.ClosedEndpoints
import LambertDigits.Profiles.Adaptive.Examples

/-! # Main Theorem and every profile example, with no remaining provider assumption

The positive branch uses the closed Proposition.  The negative examples
use the already closed Theorem.  Only the integer profile, whose finite
initial values may be arbitrary, is passed to the coefficient series.
-/

noncomputable section
open Filter Real LambertDigits.Profiles.Adaptive
open scoped Classical Topology

namespace LambertDigits.Distribution

/-- Paper: cor:sqrt (Corollary 8.3(a,b)) and thm:main-profile (Main Theorem). The full real-power threshold, including nonpositive exponents.
-/
theorem profilePowerNormalIff
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ 1 / 2 < c :=
  LambertDigits.Profiles.Adaptive.powerProfileNormalIff positiveSpreadNormality hf hC hψ hB

/-- Paper: thm:main-profile (Main Theorem), the literal floor-power coefficients.
-/
theorem profilePowerFloorNormalIff
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (profileSeries B f (fun k : ℕ => ⌊C * (k : ℝ) ^ c⌋)) ↔ 1 / 2 < c :=
  LambertDigits.Profiles.Adaptive.powerFloorNormalIff positiveSpreadNormality hf hC hB

/-- Paper: cor:sqrt (Corollary 8.3(b)), including zero and negative powers.
-/
theorem profileNonpositivePowerNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C) (hc : c ≤ 0)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.nonpositivePowerProfileNotNormal hf hC hc hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(b)), every power at or below the threshold.
-/
theorem profilePowerNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {C c : ℝ} (hC : 0 < C) (hc : c ≤ 1 / 2)
    {ψ : ℕ → ℤ} (hψ : IntegerRealization (fun x : ℝ => C * x ^ c) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.powerProfileNotNormal hf hC hc hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). Nonconstant polynomial profiles, with either sign of the leading coefficient
and arbitrary finite initial integer values.
-/
theorem profilePolynomialNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Polynomial ℝ) (hdeg : 0 < P.natDegree) (ψ : ℕ → ℤ)
    (hψ : ∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ))
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.polynomialProfileNormal positiveSpreadNormality hf P hdeg ψ hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). Every nonconstant integer-valued polynomial, including negative leading coefficients.
-/
theorem profileIntegerValuedPolynomialNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Polynomial ℝ) (hP : IntegerValuedPolynomial P) (hdeg : 0 < P.natDegree)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f (polynomialProfile P)) :=
  LambertDigits.Profiles.Adaptive.integerValuedPolynomialNormal positiveSpreadNormality hf P hP hdeg hB

/-- Paper: cor:sqrt (Corollary 8.3(a)) and thm:main-profile (Main Theorem). The integer-coefficient specialization, evaluated directly in the integers.
-/
theorem profileIntegerCoefficientPolynomialNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (P : Polynomial ℤ) (hdeg : 0 < P.natDegree) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B
      (profileSeries B f (fun n : ℕ => P.eval (n : ℤ))) :=
  LambertDigits.Profiles.Adaptive.integerCoefficientPolynomialNormal positiveSpreadNormality hf P hdeg hB

/-- Paper: cor:sqrt (Corollary 8.3(a)), every positive real linear coefficient.
-/
theorem profileLinearNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {c : ℝ} (hc : 0 < c) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => c * x) ψ) {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.linearProfileNormal positiveSpreadNormality hf hc hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a)), the x log x profile.
-/
theorem profileXLogXNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => x * log x) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.xLogXProfileNormal positiveSpreadNormality hf hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a)), sqrt(x) log(2+x).
-/
theorem profileRootLogNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x => sqrt x * log (2+x)) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.rootLogProfileNormal positiveSpreadNormality hf hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a)), sqrt(x) log log(e^e+x).
-/
theorem profileRootLogLogNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x => sqrt x * log (log (exp (exp 1)+x))) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.rootLogLogProfileNormal positiveSpreadNormality hf hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(b)), log(1+x) is nonnormal in every base.
-/
theorem profileLogNotNormal
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ}
    (hψ : IntegerRealization (fun x : ℝ => log (1+x)) ψ)
    {B : ℕ} (hB : 2 ≤ B) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) :=
  LambertDigits.Profiles.Adaptive.logProfileNotNormal hf hψ hB

/-- Paper: cor:sqrt (Corollary 8.3(a,b)), all seven named profile examples.
Source declaration: LambertDigits.Profiles.Adaptive.profileExamples.
-/
theorem profileExamples
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    (∀ (P : Polynomial ℝ), IntegerValuedPolynomial P → 0 < P.natDegree →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f (polynomialProfile P))) ∧
    (∀ (c : ℝ), 0 < c → ∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x : ℝ => c * x) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ, IntegerRealization (fun x : ℝ => x * log x) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ (C c : ℝ), 0 < C → ∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x : ℝ => C * x ^ c) ψ →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ 1 / 2 < c)) ∧
    (∀ ψ : ℕ → ℤ, IntegerRealization (fun x => sqrt x * log (2+x)) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x => sqrt x * log (log (exp (exp 1)+x))) ψ →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) ∧
    (∀ ψ : ℕ → ℤ, IntegerRealization (fun x : ℝ => log (1+x)) ψ →
      ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) :=
  LambertDigits.Profiles.Adaptive.profileExamples positiveSpreadNormality hf hB

/-- Paper: thm:main-profile (Main Theorem), the eventual smooth criterion
together with the full power threshold and every nonconstant integer-valued
polynomial. Finite initial integer profile values remain arbitrary.
-/
theorem mainProfile
    {f : ℕ → ℕ} (hf : IsFactorCount f) {B : ℕ} (hB : 2 ≤ B) :
    (∀ (φ : ℝ → ℝ) (ψ : ℕ → ℤ) (a G : ℝ), 0 < a → 1 ≤ G →
      (∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ φ x) →
      (∀ᶠ x : ℝ in atTop, 0 < deriv φ x) →
      (∃ X : ℝ, ∀ x x' : ℝ, X ≤ x → X ≤ x' →
        |x - x'| ≤ a * sqrt x → deriv φ x' ≤ G * deriv φ x) →
      IntegerRealization φ ψ →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔
        Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop)) ∧
    (∀ (C c : ℝ), 0 < C → ∀ ψ : ℕ → ℤ,
      IntegerRealization (fun x : ℝ => C * x ^ c) ψ →
      (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ) ↔ 1 / 2 < c)) ∧
    (∀ (P : Polynomial ℝ), 0 < P.natDegree → ∀ ψ : ℕ → ℤ,
      (∀ᶠ n : ℕ in atTop, (ψ n : ℝ) = P.eval (n : ℝ)) →
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (profileSeries B f ψ)) :=
  LambertDigits.Profiles.Adaptive.mainProfileWithExamples positiveSpreadNormality hf hB

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.profilePowerNormalIff
#print axioms LambertDigits.Distribution.profilePowerFloorNormalIff
#print axioms LambertDigits.Distribution.profileNonpositivePowerNotNormal
#print axioms LambertDigits.Distribution.profilePowerNotNormal
#print axioms LambertDigits.Distribution.profilePolynomialNormal
#print axioms LambertDigits.Distribution.profileIntegerValuedPolynomialNormal
#print axioms LambertDigits.Distribution.profileIntegerCoefficientPolynomialNormal
#print axioms LambertDigits.Distribution.profileLinearNormal
#print axioms LambertDigits.Distribution.profileXLogXNormal
#print axioms LambertDigits.Distribution.profileRootLogNormal
#print axioms LambertDigits.Distribution.profileRootLogLogNormal
#print axioms LambertDigits.Distribution.profileLogNotNormal
#print axioms LambertDigits.Distribution.profileExamples
#print axioms LambertDigits.Distribution.mainProfile
