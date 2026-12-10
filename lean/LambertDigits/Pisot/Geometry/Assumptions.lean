import LambertDigits.Pisot.Geometry.Series
import LambertDigits.Pisot.Geometry.TorusAssembly

/-!
# Remaining assumptions for the actual Pisot endpoints

Bertrand--Mathis is standard theory permitted by Rule 5. The multiplicative
goal and strongly additive torus sufficiency are OPEN PAPER GOALS, not
standard facts and not proof progress merely by being named.

The last proposition writes the prime part literally as a sum over
n.primeFactors. This is definitionally the existing
LambertDigits.Averages.stronglyAdditiveCompanion f. The endpoint uses that
existing construction and its actual prime-power-removal theorem.
The literal expansion avoids a large implementation import in this file.
-/

open scoped BigOperators

namespace LambertDigits.Pisot.Geometry

/-- OPEN PAPER GOAL: Theorem and its specialization to M_a.
This is nearly the first endpoint itself and counts as no proof progress.
-/
def openMultiplicativePisotNormality : Prop :=
  ∀ (β : ℝ), IsPisot β → ¬ IsIntegerBase β →
    ∀ (a : ℕ) (g : ℕ → ℤ), LambertDigits.Resonance.ZeroBlocks.IsM a g →
      IsBetaNormal β (betaSeries β g)

/-- STANDARD THEORY, restricted to nonintegral Pisot bases.

Anne Bertrand--Mathis, "Nombres normaux", JTNB 8 (1996), 397--412,
Theorem, p. 404; full-expansion/sign conventions pp. 398--399.
https://www.numdam.org/item/JTNB_1996__8_2_397_0.pdf
Original proof: BSMF 114 (1986), Theorem VIII, p. 284, proof pp. 311--314.
The explicit density is Parry (1960), Theorem, p. 404.

Exactly the greedy-Parry / consecutive-power-torus equivalence.
No unit condition and no entropy-frame or arithmetic normality assertion.
The integer case is proved in the integer torus module.
-/
def bertrandMathis1996Noninteger : Prop :=
  ∀ (β : ℝ), IsPisot β → ¬ IsIntegerBase β → ∀ t : ℝ,
    IsBetaNormal β t ↔
      HaarGeneric (torusPowerOrbit β t (pisotDegree β))

/-- OPEN PAPER GOAL: strongly additive sufficiency in Theorem.

The profile f is used only on primes and is bounded there. The sequence
in the conclusion is its existing strongly additive prime part. This
proposition is the remaining new arithmetic theorem, not standard theory.
Naming it does not prove the entropy-frame application.
-/
def openStrongAdditivePisotTorusSufficiency : Prop :=
  ∀ (β : ℝ), IsPisot β → ¬ IsIntegerBase β → ∀ f : ℕ → ℤ,
    (∃ C : ℝ, ∀ p : ℕ, p.Prime → |(f p : ℝ)| ≤ C) →
    ActivePrimeDivergence f →
    HaarGeneric (torusPowerOrbit β
      (betaSeries β (fun n => ∑ p ∈ n.primeFactors, f p)) (pisotDegree β))

end LambertDigits.Pisot.Geometry
