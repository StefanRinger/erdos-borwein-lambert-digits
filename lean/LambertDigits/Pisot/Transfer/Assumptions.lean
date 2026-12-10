import LambertDigits.Pisot.Transfer.Basis
import LambertDigits.Pisot.Transfer.CompanionMatrix
import LambertDigits.Pisot.Transfer.CubeMassEntropy
import LambertDigits.Pisot.Transfer.WeakTorusMean
import LambertDigits.Resonance.Geometry.Converse.Diophantine

/-! These are propositions passed in theorem heads, not declarations of axioms.
The additive and multiplicative frame constructions are proved in
`AdditiveFrameworkClosure` and `MultiplicativeFrameworkClosure`. The paper's entropy
transition, Lemma, is now proved in `TorusEntropyConclusion` under
the separately identified standard maximum-entropy theorem.
-/

namespace LambertDigits.Pisot.Transfer

/-- STANDARD THEORY, not the paper's weak-limit argument. Every invariant
probability admits an entropy bound dominating all finite cube-partition
rates; it is at most log_2(beta), and equality characterizes Haar.

This is the finite-partition consequence of the variational principle,
the toral entropy formula and uniqueness of the maximum-entropy measure.
Reference for the noninvertible hyperbolic toral case: E. Mihailescu,
"Approximations for Gibbs states of arbitrary Hölder potentials on
hyperbolic folded sets", DCDS 32 (2012), 961--975, Proposition and
the toral specialization on p. 974; https://www.imar.ro/~mihailes/distribution11.pdf.

No orbit, empirical law, weak-limit assertion or genericity conclusion
occurs in this standard-theory input. It remains an explicit additional
assumption beyond Bertrand--Mathis until independently formalized.
-/
def standardTorusMaximalEntropy : Prop :=
  ∀ (q : ℕ) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ), IsPisotMatrix A β →
    ∀ (ν : MeasureTheory.ProbabilityMeasure (UnitAddTorus (Fin q)))
      (hν : MeasureTheory.MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
        (ν : MeasureTheory.Measure (UnitAddTorus (Fin q)))
        (ν : MeasureTheory.Measure (UnitAddTorus (Fin q)))),
      ∃ κ : ℝ, κ ≤ Real.logb 2 β ∧
        (κ = Real.logb 2 β → ν = haarLaw q) ∧
        ∀ (J : ℕ) (hJ : 0 < J) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J),
          (cubeBlockEntropy_subadditive A J hJ ν hν θ).lim ≤ κ

/-- STANDARD THEORY: the finite irrationality-type consequence of the
Baker--Wüstholz lower bound for linear forms in two algebraic logarithms.
The statement is for arbitrary real algebraic integers beta > 1 and
integers a >= 2; it contains no Pisot, coefficient, orbit or normality
hypothesis. Irrationality of the particular Pisot ratio is proved
elementarily in `PisotNonresonance`, separately from this literature input.

Exact conclusion: there are kappa >= 2 and c > 0 such that, for every
integer p and every natural q >= 1,
  c * q^(-kappa) <= |log(beta)/log(a) - p/q|.

Source: Baker--Wüstholz, "Logarithmic forms and group varieties",
J. reine angew. Math. 442 (1993), 19--62, p. 20. The general algebraic
logarithm bound is also stated in G. Wüstholz, "One Century of
Logarithmic Forms", pp. 5--6, Cambridge excerpt:
https://assets.cambridge.org/97805218/07999/excerpt/9780521807999_excerpt.pdf.
This explicitly remains an additional standard-theory assumption. -/
def standardBakerAlgebraicLogarithms : Prop :=
  ∀ (β : ℝ) (a : ℕ), IsIntegral ℤ β → 1 < β → 2 ≤ a →
    Irrational (Real.log β / Real.log (a : ℝ)) →
      LambertDigits.Resonance.Geometry.Converse.HasFiniteType (Real.log β / Real.log (a : ℝ))

end LambertDigits.Pisot.Transfer
