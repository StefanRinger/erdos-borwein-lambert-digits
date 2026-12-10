import LambertDigits.Distribution

/-! # English vocabulary for the Lambert-series paper

Each abbreviation preserves the exact
internal definition; Mathlib objects are used directly whenever no new concept
is needed. No mathematical hypothesis is discharged by renaming it.
-/

noncomputable section
open scoped BigOperators Classical Topology
namespace LambertDigits

/-- Normality in the integer base B: every finite canonical word has its uniform natural frequency. The signed circle convention is equivalent to the paper's absolute-value convention.
-/
abbrev isNormal (B : ℕ) (x : ℝ) : Prop :=
  LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B x

/-- A Pisot number: a real algebraic integer greater than one whose other conjugates have modulus less than one.
-/
abbrev isPisot (β : ℝ) : Prop :=
  LambertDigits.Pisot.Geometry.IsPisot β

/-- The condition that β is an integer, used to separate integral and nonintegral Pisot bases.
-/
abbrev isIntegerBase (β : ℝ) : Prop :=
  LambertDigits.Pisot.Geometry.IsIntegerBase β

/-- Normality of the full greedy expansion of |x| in base β with respect to the Parry measure, after the paper's radix normalization.
-/
abbrev isBetaNormal (β x : ℝ) : Prop :=
  LambertDigits.Pisot.Geometry.IsBetaNormal β x

/-- The coefficient series α_B(g) = ∑_{n≥1} g(n) B^{-n}, with positive integer indices.
-/
abbrev integerSeries (B : ℕ) (g : ℕ → ℤ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.seriesValue B g

/-- The coefficient series ∑_{n≥1} g(n) β^{-n} in a real base.
-/
abbrev betaSeries (β : ℝ) (g : ℕ → ℤ) : ℝ :=
  LambertDigits.Pisot.Geometry.betaSeries β g

/-- The Lambert value E(B) = ∑_{n≥1} (B^n - 1)^{-1}; for B > 1 it also equals ∑_{n≥1} τ(n) B^{-n} (equation (1.1)). -/
abbrev lambertValue (B : ℕ) : ℝ :=
  LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein B

/-- The Lambert value E(β) = ∑_{n≥1} (β^n - 1)^{-1} in a real base; the divisor-series identity holds for β > 1 (equation (1.1)). -/
abbrev lambertValueReal (β : ℝ) : ℝ :=
  LambertDigits.Pisot.Transfer.erdosBorweinBeta β

/-- The ordered k-fold divisor function d_k(n), counting ordered factorizations into k positive factors.
-/
abbrev orderedDivisorCount (k n : ℕ) : ℕ :=
  LambertDigits.Applications.Classical.orderedDivisorCount k n

/-- The divisor function τ(n), expressed using Mathlib's finite set of natural divisors (equation (1.1)). -/
abbrev divisorCount (n : ℕ) : ℕ :=
  n.divisors.card

/-- The binary series α₂(2^ω) = ∑_{n≥1} 2^{ω(n)-n} of Theorem.
-/
abbrev binaryPrimeFactorSeries : ℝ :=
  LambertDigits.Digits.Laws.qTwo

/-- Membership in the uniform multiplicative class 𝓜_a: common nonnegative local values G(0)=1, G(1)=a≥2 and exponential prime-power growth, with the coefficient at zero unused.
-/
abbrev isUniformMultiplicative (a : ℕ) (g : ℕ → ℤ) : Prop :=
  LambertDigits.Resonance.ZeroBlocks.IsM a g

/-- Multiplicative independence of a and B: a^r ≠ B^t for every pair of positive natural exponents.
-/
abbrev isMultiplicativelyIndependent (a B : ℕ) : Prop :=
  LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent a B

/-- The natural prefix frequency X^{-1} #{1≤m≤X: P(m)}, with a real cutoff X.
-/
abbrev naturalFrequency (P : ℕ → Prop) (X : ℝ) : ℝ :=
  LambertDigits.Correlation.Natural.natFrequencyReal P X

/-- The frequency among positive starting positions up to the real cutoff X of the canonical base-B word of length R and code v.
-/
abbrev naturalWordFrequency (B R : ℕ) (x : ℝ) (v : ℕ) (X : ℝ) : ℝ :=
  LambertDigits.Correlation.Natural.natWordFrequencyReal B R x v X

/-- The real dyadic average Y^{-1} ∑_{Y<m≤2Y} a(m), using all real scales.
-/
abbrev dyadicMean (a : ℕ → ℝ) (Y : ℝ) : ℝ :=
  LambertDigits.Digits.Laws.realScaleMean a Y

/-- The canonical base-B word frequency on (Y,2Y], divided by the real scale Y.
-/
abbrev dyadicWordFrequency (B R : ℕ) (x : ℝ) (v : ℕ) (Y : ℝ) : ℝ :=
  LambertDigits.Digits.Laws.scaleWordFrequency B R x v Y

/-- The nonnegative integer-valued additive functions with w(p)=1 at every prime; additivity is required on positive coprime inputs and no prime-power growth bound is imposed.
-/
abbrev PrimeUnitAdditive (w : ℕ → ℕ) : Prop :=
  LambertDigits.Additive.Model.Class w

/-- The tame prime-power condition w(p^j) ≤ Cj for one fixed natural C≥1, every prime p and j≥1.
-/
abbrev isTameAdditive (w : ℕ → ℕ) : Prop :=
  LambertDigits.Additive.Model.tame w

/-- The additive shift n ↦ n+w(n), whose images and representations are studied.
-/
abbrev additiveShift (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  LambertDigits.Additive.Model.shift w n

/-- The representation count H_w(m) = #{n≥1: n+w(n)=m}.
-/
abbrev representationCount (w : ℕ → ℕ) (m : ℕ) : ℕ :=
  LambertDigits.Additive.Model.H w m

/-- The number of targets in (Y,2Y] with H_w(m)=0, at a real scale Y.
-/
abbrev dyadicNonvalueCount (w : ℕ → ℕ) (Y : ℝ) : ℕ :=
  LambertDigits.Additive.Model.Vdyadic w Y

/-- The number of positive targets m≤X with at least two representations under n+w(n).
-/
abbrev multipleRepresentationCount (w : ℕ → ℕ) (X : ℝ) : ℕ :=
  LambertDigits.Additive.Model.Mtwo w X

/-- The image of the positive integers under h; its complement is the nonvalue set.
-/
abbrev positiveImage (h : ℕ → ℕ) : Set ℕ :=
  LambertDigits.Arithmetic.Model.positiveImage h

/-- The lower natural density of A, defined by the liminf of positive prefix proportions.
-/
abbrev lowerNaturalDensity (A : Set ℕ) : ℝ :=
  LambertDigits.Arithmetic.Model.lowerNaturalDensity A

/-- The positive-prefix proportion of nonzero coefficients g(n), with natural cutoff N.
-/
abbrev supportProportion (g : ℕ → ℤ) (N : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportProportion g N

/-- The lower natural support density δ(g); the existence of the corresponding density limit is asserted in Theorem.
-/
abbrev supportDensity (g : ℕ → ℤ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity g

/-- The liminf of the dyadic frequencies of P along natural scales N.
-/
abbrev lowerDyadicFrequencyNat (P : ℕ → Prop) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.lowerFrequency P

/-- The liminf of the dyadic frequencies of P along all real scales, as in the zero-block bounds of Theorems.
-/
abbrev realLowerDyadicFrequency (P : ℕ → Prop) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.realLowerFrequency P

/-- The one-sided zero-block event {B^n x} < B^{-L}, for a length L and starting position n.
-/
abbrev oneSidedZeroBlock (B : ℕ) (x : ℝ) (L n : ℕ) : Prop :=
  LambertDigits.Resonance.ZeroBlocks.oneSidedEvent B x L n

/-- The condition f=ω or f=Ω, using Mathlib's counts of distinct or repeated prime factors.
-/
abbrev isFactorCount (f : ℕ → ℕ) : Prop :=
  LambertDigits.Profiles.Adaptive.IsFactorCount f

/-- The profile series ∑_{n≥1} ψ(f(n)) B^{-n}, with arbitrary permitted initial integer profile values.
-/
abbrev profileSeries (B : ℕ) (f : ℕ → ℕ) (ψ : ℕ → ℤ) : ℝ :=
  LambertDigits.Profiles.Adaptive.profileSeries B f ψ

/-- The condition ψ(k)=⌊φ(k)⌋ for all sufficiently large natural k; finite initial integer values are unrestricted.
-/
abbrev integerRealization (φ : ℝ → ℝ) (ψ : ℕ → ℤ) : Prop :=
  LambertDigits.Profiles.Adaptive.IntegerRealization φ ψ

/-- The atomless compound-Poisson circle law of E(2), with the canonical divisor-mark density already supplied (Theorem and Corollary).
-/
abbrev divisorBinaryLaw : MeasureTheory.Measure ℝ :=
  LambertDigits.Digits.Laws.tauCircleLaw LambertDigits.Digits.Laws.elementaryMarkDensity LambertDigits.Digits.Laws.elementaryMarkDensity_spec

/-- The unmarked Poisson circle law of α₂(2^ω) (Theorem and Corollary).
-/
abbrev unmarkedBinaryLaw : MeasureTheory.Measure ℝ :=
  LambertDigits.Digits.Laws.unmarkedCircleLaw

/-- The zero-digit probability of E(2), equal to the divisor circle law of [0,1/2).
-/
abbrev divisorZeroProbability : ℝ :=
  LambertDigits.Certificates.pZeroErdosBorwein

/-- The zero-digit probability of α₂(2^ω), equal to the unmarked circle law of [0,1/2).
-/
abbrev primeFactorZeroProbability : ℝ :=
  LambertDigits.Certificates.pZeroQTwo

end LambertDigits
