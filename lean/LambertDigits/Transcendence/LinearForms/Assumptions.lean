import LambertDigits.Transcendence.LinearForms.Basis
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! # Exact proof obligations of the CW specialization

These are definitions of propositions, not axioms. Their use appears
as a parameter in every dependent theorem statement. None of these
propositions asserts a logarithmic bound or finite type.

Now fully established: `saturationReduction` in `Saturation.lean`,
`kummerParitySeparation` in `KummerJets.lean`, and `cwParameterArithmetic`
in `Parameter.lean`. The auxiliary function in `AuxiliaryFunctionExponent.lean`
and the uniform algebraic jet-value gap in `ValueGap.lean` are also fully
established. `AnalyticHalfLatticeStep` is likewise fully established
in `AnalyticHalfLatticeStep.lean`. The definitions are retained
as exact interfaces; the stated contracts are established.

CW = Cijsouw--Waldschmidt, Compositio Math. 34 (1977), 173--197.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

open LambertDigits.Resonance.Geometry.Converse

/-- Independent finite saturation in the fixed number field; CW the relevant section,
pp.191--195, here in positive algebraic-integer triangular form.
Contains no Diophantine lower bound.
-/
def saturationReduction : Prop :=
  ∀ (β : ℝ) (a : ℕ), IsIntegral ℤ β → 1 < β → 2 ≤ a →
    Irrational (Real.log β / Real.log (a : ℝ)) →
      ∃ (b : BakerPair) (A D : ℕ) (E : ℤ),
        1 ≤ A ∧ 1 ≤ D ∧ E ≤ 0 ∧
        Real.log (a : ℝ) = (A : ℝ) * Real.log (b.u : ℝ) +
          (E : ℝ) * Real.log (b.v : ℝ) ∧
        Real.log β = (D : ℝ) * Real.log (b.v : ℝ)

/-- CW the relevant section, Step 1, pp.185--186. The coefficients lie in ℤ.
The auxiliary function exists without a smallness assumption on the linear
form. The constant a_c is chosen before ν, B, p, and q.
-/
def feldmanAuxiliaryFunction : Prop :=
  ∀ b : BakerPair, ∃ a_c : ℝ, 0 < a_c ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ ν : ℕ, N ≤ ν → ∃ B₀ : ℝ, 2 ≤ B₀ ∧
      ∀ B : ℝ, B₀ ≤ B → ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        logarithmicHeight p q ≤ B →
        let P := cwParameters b.degree ν B
        ∃ c : CWCoefficients P,
          cwSupport P 0 c ∧ cwNonzero P c ∧
          cwCoefficientBound P c (Real.exp (a_c * cwScale ν 7 B)) ∧
          cwIntegerJets b P p q 0 c

/-- CW Lemma, p.188, with fixed field K(√u,√v).
This is a lower bound for concrete algebraic jet values, not for the
transcendental linear form in logarithms. No lattice zeros are assumed.
-/
def algebraicValueGap : Prop :=
  ∀ (b : BakerPair) (a_c : ℝ), 0 < a_c →
    ∃ g : ℝ, 0 < g ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ ν : ℕ, N ≤ ν → ∃ B₀ : ℝ, 2 ≤ B₀ ∧
        ∀ B : ℝ, B₀ ≤ B → ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
          logarithmicHeight p q ≤ B →
          let P := cwParameters b.degree ν B
          ∀ J : ℕ, J < P.last → ∀ c : CWCoefficients P,
            cwSupport P J c →
            cwCoefficientBound P c (Real.exp (a_c * cwScale ν 7 B)) →
            ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
              s < 2 ^ (J + 1) * P.S → Odd s →
              cwJet b P p q J r k c ((s : ℝ) / 2) = 0 ∨
                Real.exp (-g * cwScale ν 7 B) ≤
                  |cwJet b P p q J r k c ((s : ℝ) / 2)|

/-- CW Lemma and the relevant section Step 2, pp.187--190; the stronger power ν^8
versus ν^7 is explicit. Pure analytic propagation under an assumed small
linear form and already available zero values.
-/
def analyticHalfLatticeStep : Prop :=
  ∀ (b : BakerPair) (a_c : ℝ), 0 < a_c →
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ ν : ℕ, N ≤ ν → ∃ B₀ : ℝ, 2 ≤ B₀ ∧
        ∀ B : ℝ, B₀ ≤ B → ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
          logarithmicHeight p q ≤ B →
          let P := cwParameters b.degree ν B
          ∀ J : ℕ, J < P.last → ∀ c : CWCoefficients P,
            cwSupport P J c →
            cwCoefficientBound P c (Real.exp (a_c * cwScale ν 7 B)) →
            cwIntegerJets b P p q J c →
            |cwLinearForm b p q| ≤ Real.exp (-cwScale ν 9 B) →
            ∀ r k s : ℕ, (r + k) * 2 ^ (J + 1) < P.T →
              s < 2 ^ (J + 1) * P.S → Odd s →
              |cwJet b P p q J r k c ((s : ℝ) / 2)| ≤
                Real.exp (-(cwScale ν 8 B / 1000))

/-- CW Lemma, pp.181--182, and parity decomposition, pp.189--190.
A single nonzero coefficient slice satisfies all new jet equations
simultaneously. The coefficient bound does not increase.
-/
def kummerParitySeparation : Prop :=
  ∀ (b : BakerPair) (P : CWParameters) (p : ℤ) (q : ℕ), 1 ≤ q →
    ∀ (J : ℕ) (c : CWCoefficients P) (K : ℝ),
      cwSupport P J c → cwNonzero P c → cwCoefficientBound P c K →
      cwHalfIntegerJets b P p q J c →
      ∃ c' : CWCoefficients P,
        cwSupport P (J + 1) c' ∧ cwNonzero P c' ∧
        cwCoefficientBound P c' K ∧ cwIntegerJets b P p q (J + 1) c'

/-- Only elementary parameter arithmetic for the specified choice.
No polynomials, algebraic numbers, or linear forms in logarithms occur here. -/
def cwParameterArithmetic : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (g : ℝ), 0 < g → ∀ (N : ℕ), 2 ≤ N →
    ∃ ν : ℕ, N ≤ ν ∧ ∀ B : ℝ, 2 ≤ B →
      CWParameterFacts (cwParameters d ν B) ∧
        g * cwScale ν 7 B < cwScale ν 8 B / 1000

end LambertDigits.Transcendence.LinearForms
