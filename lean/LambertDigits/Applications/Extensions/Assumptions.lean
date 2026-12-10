

import LambertDigits.Applications.Classical.AbelMertensHead
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:res-partial-scope (Remark G.5), the exact active prime set.
-/
def modFourActivePrimes : Set ℕ := {p | p.Prime ∧ p % 4 = 3}

/-- Paper: prime:modfour (Equation (the corresponding statement)), as consumed by
rem:res-partial-scope (Remark G.5). Exact named prime adapter:
the actual prime Abel sum in the fixed class 3 mod 4 has logarithmic
coefficient one half and a uniformly bounded error as s tends to 1 from above.
This proposition is not asserted here. It is discharged by
`modFourPrimeAbelBoundClosed` through the paper's Q(i) argument;
it is not a literature exception.
-/
def ModFourPrimeAbelBound : Prop :=
  LambertDigits.Applications.Classical.PrimeAbelBound modFourActivePrimes (1 / 2)

/-- Paper: lem:normal-transfers (Lemma A.3(a)). The exact cited scalar
case of J. E. Maxfield, Normal k-tuples, Pacific J. Math. 3 (1953),
Theorem 6, pp. 194–195: nonzero rational multiplication preserves
normality. Applying it also to the reciprocal gives this equivalence.
Only this literature proposition remains a parameter; the translation
and affine denominator steps are proved in `RationalAffineTransfer`. -/
def RationalMultiplicationNormalTransfer : Prop :=
  ∀ (B : ℕ), 2 ≤ B → ∀ (x : ℝ) (a : ℚ), a ≠ 0 →
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)

/-- Paper: lem:normal-transfers (Lemma A.3(a)). The internal
rational-affine contract used by Remark. It is discharged from the
strictly smaller cited multiplication contract by the actual integer
translation and rational denominator proof in `RationalAffineTransfer`.
This is a proposition definition, not an axiom declaration.
-/
def RationalAffineNormalTransfer : Prop :=
  ∀ (B : ℕ), 2 ≤ B → ∀ (x : ℝ) (a b : ℚ), a ≠ 0 →
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B ((a : ℝ) * x + (b : ℝ)) ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)

/-- Paper: lem:normal-transfers (Lemma A.3(b)). The paper's own
integer-power-base contract. It is discharged by
`powerBaseNormalTransfer`, using the actual Haar-progression and
scalar-circle proofs in `NormalPowerTransfer`; no literature parameter
is retained for this assertion. -/
def PowerBaseNormalTransfer : Prop :=
  ∀ (B r : ℕ), 2 ≤ B → 1 ≤ r → ∀ x : ℝ,
    (LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (B ^ r) x ↔
      LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x)

/-- Paper: rem:signed-lambert-combinations (Remark 9.3), the exact positive
index series expansion of the whole signed integer combination. The
three function arguments are instantiated with the actual coefficients,
literal EB series, and literal q-logarithm; this is not a normality input. -/
def SignedLambertExpansionInput
    (coeff : Bool → ℤ → ℤ → ℕ → ℤ) (EB L : ℝ → ℝ) : Prop :=
  ∀ (negative : Bool) (B : ℕ), 2 ≤ B → ∀ c1 c2 : ℤ,
    (∑' n : ℕ+, (coeff negative c1 c2 n : ℝ) / (B : ℝ) ^ (n : ℕ)) =
      (c1 : ℝ) * EB (if negative then -(B : ℝ) else (B : ℝ)) +
      (c2 : ℝ) * L (if negative then -(B : ℝ) else (B : ℝ))

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the specific parity-mass
bound left by the finite Euler product calculation. The argument rho will
be the actual d4 mark/source-phase density, not freely chosen model data. -/
def D4ParityMassBound (rho : ℕ → ℕ → ℝ) : Prop :=
  (∑' u : ℕ, rho u 0) - (∑' u : ℕ, rho u 1) ≤ -(1 / 9 : ℝ)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full first moment of
the actual odd unit mark, after removing every prime/valuation cutoff.
Summability is explicit, so the totalized tsum cannot hide divergence. -/
def D4FullMarkMomentBound (rho : ℕ → ℕ → ℝ) : Prop :=
  Summable (fun u : ℕ => (u : ℝ) * (rho u 0 + rho u 1)) ∧
    let M := ∑' u : ℕ, (u : ℝ) * (rho u 0 + rho u 1)
    0 ≤ M ∧ M < 1762

/-- Paper: prop:carry-phase-d4 (Proposition D.2), finite character
orthogonality plus the absolutely controlled tail, for the complete circle
Fourier coefficients F.
-/
def D4AlternatingFourierTail (F : ℕ → ℤ → ℂ) (rho : ℕ → ℕ → ℝ) : Prop :=
  ∀ (ψ R : ℕ), 1 ≤ R →
    |(∑ k ∈ Finset.range (2 ^ R), (-1 : ℝ) ^ k * Real.log ‖F ψ k‖) /
        (2 : ℝ) ^ R - 2 * ∑' u : ℕ, rho u ((ψ + 1) % 2)| ≤
      2 * Real.pi * (∑' u : ℕ, (u : ℝ) * (rho u 0 + rho u 1)) /
        (2 : ℝ) ^ R

end LambertDigits.Applications.Extensions
