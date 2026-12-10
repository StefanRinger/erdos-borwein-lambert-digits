import LambertDigits.ResonanceVocabulary
import LambertDigits.Distribution.BoundedPrimeLaws

/-! # Vocabulary for representations, Pisot bases, and profiles

All abbreviations retain the
original definitions; they introduce no mathematical assumption or new axiom.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- Additivity on positive coprime inputs for a nonnegative integer-valued arithmetic function.
-/
abbrev isNonnegativeAdditive (w : ℕ → ℕ) : Prop :=
  LambertDigits.Additive.Model.additive w

/-- The number of positive sources n ≤ X sharing n+w(n) with a smaller positive source.
-/
abbrev repeatedSourceCount (w : ℕ → ℕ) (X : ℝ) : ℕ :=
  LambertDigits.Additive.Model.repeatedSources w X

/-- The count G_w(N) of ordered distinct positive source pairs up to N with the same additive-shift image.
-/
abbrev orderedCollisionCount (w : ℕ → ℕ) (N : ℕ) : ℕ :=
  LambertDigits.Additive.Model.G w N

/-- The bound #{Y<m≤2Y: H_w(m)=0} ≥ (d−ε)Y eventually on every real scale for every ε>0.
-/
abbrev hasDyadicNonvalueLowerBound (w : ℕ → ℕ) (d : ℝ) : Prop :=
  LambertDigits.Additive.Model.dyadicLowerBound w d

/-- The bound #{1≤m≤X: H_w(m)=0} ≥ (d−ε)X eventually on every real scale for every ε>0.
-/
abbrev hasPrefixNonvalueLowerBound (w : ℕ → ℕ) (d : ℝ) : Prop :=
  LambertDigits.Additive.Model.globalLowerBound w d

/-- Divergence to infinity of the reciprocal sum of the active primes in P, without a Mertens-rate assumption.
-/
abbrev activeSetDivergence (P : Set ℕ) : Prop :=
  LambertDigits.Normality.Divergence.ActivePrimeDivergence P

/-- The active primes {p: w(p) ≠ 0} of a nonnegative additive function.
-/
abbrev additiveActivePrimes (w : ℕ → ℕ) : Set ℕ :=
  {p | p.Prime ∧ w p ≠ 0}

/-- The gcd of b∈{1,…,C} for which the primes satisfying w(p)=b have divergent reciprocal sum.
-/
abbrev activePrimeGcd (w : ℕ → ℕ) (C : ℕ) : ℕ :=
  LambertDigits.Additive.activePrimeGcd w C

/-- The natural lower density π_b of n+w(n) ≡ b mod g, whose equality with the natural density is asserted in Corollary.
-/
abbrev shiftResidueDensity (w : ℕ → ℕ) (g b : ℕ) : ℝ :=
  LambertDigits.Additive.shiftResidueDensity w g b

/-- The nonvalues H_w(m)=0 with Y<m≤2Y and m≡b mod g.
-/
abbrev phaseDyadicVoidCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (Y : ℝ) : ℕ :=
  LambertDigits.Additive.phaseDyadicVoidCount w g b Y

/-- The mean void probability g⁻¹∑_b exp(−gπ_b) in Corollary.
-/
abbrev phaseVoidConstant (w : ℕ → ℕ) (g : ℕ) : ℝ :=
  LambertDigits.Additive.phaseVoidConstant w g

/-- The ordered collision coefficient g∑_b π_b² in Corollary.
-/
abbrev phaseCollisionConstant (w : ℕ → ℕ) (g : ℕ) : ℝ :=
  LambertDigits.Additive.phaseCollisionConstant w g

/-- The targets 1≤m≤X with m≡b mod g and H_w(m)=k.
-/
abbrev phasePrefixAtomCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (k : ℕ) (X : ℝ) : ℕ :=
  LambertDigits.Additive.phasePrefixAtomCount w g b k X

/-- The targets Y<m≤2Y with m≡b mod g and H_w(m)=k.
-/
abbrev phaseDyadicAtomCount (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (k : ℕ) (Y : ℝ) : ℕ :=
  LambertDigits.Additive.phaseDyadicAtomCount w g b k Y

/-- The Poisson mass exp(−gπ_b)(gπ_b)^k/k!, including phases of rate zero.
-/
abbrev phasePoissonAtom (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (k : ℕ) : ℝ :=
  LambertDigits.Additive.phasePoissonAtom w g b k

/-- The nonlinear displacement w_α(n)=⌊ω(n)^α⌋ used for 1/2<α<3.
-/
abbrev powerFactorCountShift (α : ℝ) (n : ℕ) : ℕ :=
  LambertDigits.Additive.powerOmegaShift α n

/-- The count N₁(X) of positive n≤X whose image n+ω(n) has another positive source, with no upper bound on that partner.
-/
abbrev partnerSourceCount (X : ℝ) : ℕ :=
  LambertDigits.Pairs.Logarithmic.N1 X

/-- The count N₂(X) of unordered distinct positive sources up to X with equal n+ω(n).
-/
abbrev unorderedOmegaCollisionCount (X : ℝ) : ℕ :=
  LambertDigits.Pairs.Logarithmic.N2 X

/-- The three limits N₁(X)/X→1−e⁻¹, N₂(X)/X→1/2, and #{m≤X:H_ω(m)=k}/X→e⁻¹/k! for every k along l.
-/
abbrev equalValueAsymptotics (l : Filter ℝ) : Prop :=
  LambertDigits.Pairs.Logarithmic.asymptoticsOn l

/-- The sufficient upper test limsup_{X→∞} N₂(X)/X≤1/2, formulated in the extended reals without an extra boundedness assumption.
-/
abbrev hasCumulativeCollisionUpperBound  : Prop :=
  LambertDigits.Pairs.Logarithmic.upperPairBound

/-- The density κ of original mark pairs in S satisfying E(n+b)−E(n)≡m mod t.
-/
abbrev hasGapPhaseDensity {c t : ℕ} (d : PureLocalFactors c t) (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (κ : ℝ) : Prop :=
  LambertDigits.Pairs.FixedGap.HasPhaseDensity d b m S κ

/-- The count of exact exponent differences m and original mark pairs in S, multiplied by 2√(π log log X)/X (equation (4.6)). -/
abbrev normalizedGapPrefixCount {c t : ℕ} (d : PureLocalFactors c t) (b : ℕ) (m : ℤ) (S : Set (ℤ × ℤ)) (X : ℝ) : ℝ :=
  LambertDigits.Pairs.FixedGap.normalizedPrefixCount d b m S X

/-- The relative fixed-gap error (log log log X)²(log log X)^(−1/4) in Corollary.
-/
abbrev fixedGapErrorRate (X : ℝ) : ℝ :=
  LambertDigits.Pairs.FixedGap.relativeErrorRate X

/-- The odd part U_τ(n) of the divisor count τ(n).
-/
abbrev divisorOddPart (n : ℕ) : ℕ :=
  LambertDigits.Digits.Laws.markU n

/-- The density c_{τ,a/a′} of a′U_τ(n+1)=aU_τ(n), independent of the binary exponent of the ratio.
-/
abbrev divisorRatioConstant (a a' : ℕ) : ℝ :=
  LambertDigits.Pairs.FixedGap.tauRatioConstant a a'

/-- The equality density c_τ=c_{τ,1} for adjacent divisor counts.
-/
abbrev divisorEqualityConstant  : ℝ :=
  LambertDigits.Pairs.FixedGap.tauEqualityConstant

/-- Membership in 𝓜*_a: the signed exceptional local products and uniform exponential bounds, with divergent active reciprocal sum and no Mertens-rate condition.
-/
abbrev isExtendedMultiplicative (a : ℕ) (g : ℕ → ℤ) : Prop :=
  LambertDigits.Normality.Divergence.IsMStarDiv a g

/-- The signed near-integer event ‖B^n x‖<B^(−L) in the resonant zero-block theorem.
-/
abbrev nearIntegerZeroBlock (B : ℕ) (x : ℝ) (L n : ℕ) : Prop :=
  LambertDigits.Resonance.ZeroBlocks.zeroEvent B x L n

/-- Ordinary Cesàro uniform distribution on the finite-dimensional torus, tested against every continuous complex function and its Haar probability integral.
-/
abbrev haarGeneric {ι : Type*} [Fintype ι] (x : ℕ → UnitAddTorus ι) : Prop :=
  LambertDigits.Pisot.Geometry.HaarGeneric x

/-- The consecutive-power orbit (β^m x,…,β^(m+q−1)x) modulo ℤ^q.
-/
abbrev torusPowerOrbit (β x : ℝ) (q : ℕ) : ℕ → UnitAddTorus (Fin q) :=
  LambertDigits.Pisot.Geometry.torusPowerOrbit β x q

/-- The degree of the integral minimal polynomial of β.
-/
abbrev pisotDegree (β : ℝ) : ℕ :=
  (minpoly ℤ β).natDegree

/-- An integral matrix with irreducible characteristic polynomial, eigenvalue β>1 and all other eigenvalues of modulus less than one; unimodularity is not required.
-/
abbrev isPisotMatrix {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) : Prop :=
  LambertDigits.Pisot.Transfer.IsPisotMatrix A β

/-- The orbit of x under the integral torus endomorphism induced by A.
-/
abbrev matrixOrbit {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (x : UnitAddTorus (Fin q)) : ℕ → UnitAddTorus (Fin q) :=
  LambertDigits.Pisot.Transfer.matrixOrbit A x

/-- The torus point x_u=(∑_{n≥1}u(n)β^(−n))P_u v on the expanding direction.
-/
abbrev matrixSeriesPoint {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (v : Fin q → ℤ) (u : ℕ → ℤ) : UnitAddTorus (Fin q) :=
  LambertDigits.Pisot.Transfer.matrixSeriesPoint A β v u

/-- The thin divisor perturbation e(n)=∑_{a|n}c_a, retaining the divisor one.
-/
abbrev fullDivisorSum (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ a ∈ n.divisors, c a

/-- Divergence of ∑_{p:f(p)≠0}1/p for an integer-valued additive function, expressed by nonsummability of its nonnegative prime series.
-/
abbrev activePrimeDivergence (f : ℕ → ℤ) : Prop :=
  ¬ Summable (fun p : Nat.Primes => if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)

/-- The condition χ(r)≠0 whenever gcd(r,k)=1, required for the periodic-factor sufficiency direction.
-/
abbrev isNonzeroOnReducedResidues (k : ℕ) (χ : ℤ → ℤ) : Prop :=
  LambertDigits.Pisot.Twist.ReducedNonzero k χ

/-- The series ∑_{n≥1}(χ(n)f(n)+∑_{a|n}c_a+π(n))β^(−n) with periodic factors and a thin perturbation.
-/
abbrev periodicFactorSeries (β : ℝ) (χ : ℤ → ℤ) (f c : ℕ → ℤ) (π : ℤ → ℤ) : ℝ :=
  LambertDigits.Pisot.Twist.twistSeries β χ f c π

/-- The profile assumptions (K:slope): eventual monotonicity in either direction, c>0, Γ≥1, nonnegative slopes and the two linear bounds on every root-size integer window.
-/
abbrev ProfileRegularity (ψ : ℕ → ℤ) (N : ℕ) (c Γ : ℝ) (s : ℕ → ℝ) : Prop :=
  LambertDigits.Profiles.Adaptive.ProfileClass ψ N c Γ s

/-- The divergence s_v√v→∞ along natural v in the profile criterion.
-/
abbrev spreadDiverges (s : ℕ → ℝ) : Prop :=
  LambertDigits.Profiles.Adaptive.SpreadDiverges s

/-- The divergence |ψ(v+⌊√v⌋)−ψ(v)|→∞ along natural v.
-/
abbrev rootVariationDiverges (ψ : ℕ → ℤ) : Prop :=
  LambertDigits.Profiles.Adaptive.RootVariationDiverges ψ

/-- A real polynomial taking integer values at all nonnegative integers.
-/
abbrev isIntegerValuedPolynomial (P : Polynomial ℝ) : Prop :=
  LambertDigits.Profiles.Adaptive.IntegerValuedPolynomial P

/-- The integer polynomial profile ψ(n)=⌊P(n)⌋, equal to P(n) whenever P is integer-valued.
-/
abbrev polynomialProfile (P : Polynomial ℝ) (n : ℕ) : ℤ :=
  ⌊P.eval (n : ℝ)⌋

end LambertDigits
