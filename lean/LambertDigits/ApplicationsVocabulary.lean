import LambertDigits.Basic
import LambertDigits.VocabularyCore
import LambertDigits.ResonanceVocabulary
import LambertDigits.Distribution.Applications
import LambertDigits.Distribution.FrameworkShort
import LambertDigits.Distribution.ThinSeriesAssembly
import LambertDigits.Distribution.GaloisClassification
import LambertDigits.Distribution.GaussianFramework
import LambertDigits.Distribution.QuadraticReciprocals
import LambertDigits.Distribution.PrimeIndices
import LambertDigits.Distribution.PisotApplications
import LambertDigits.Distribution.GaloisBinary
import LambertDigits.Distribution.GaussianNatural
import LambertDigits.Distribution.QuadraticCharacterLaws
import LambertDigits.Distribution.GaussianUnitMass
import LambertDigits.Distribution.PureGaloisNatural
import LambertDigits.Distribution.NormalityTransfers

/-! # Vocabulary for applications and ideal Lambert series

The abbreviations retain the exact internal
definitions. Thinness and reciprocal-sum divergence are expressed directly
with `Summable` in the public statements; cyclotomic fields use Mathlib's
`CyclotomicField` directly.
-/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators NumberField Topology
universe u

namespace LambertDigits

/-- The original alternating q-logarithm L_q(2).
-/
noncomputable abbrev qLogTwo (q : ℝ) : ℝ := LambertDigits.Applications.Classical.qLogTwo q

/-- The plus Lambert series sum of 1/(q^n+1), as in equation (9.1). -/
noncomputable abbrev plusLambertValueAt (q : ℝ) : ℝ :=
  LambertDigits.Applications.Classical.plusLambertValueAt q

/-- The weighted Lambert series sum of c_a/(B^a-1) in Proposition;
the natural index zero contributes zero.
-/
noncomputable abbrev thinLambertSeries (B : ℕ) (c : ℕ → ℤ) : ℝ :=
  LambertDigits.Applications.Classical.lambertSeries B c

/-- A finite base-B rational expansion, including the integers, as in
Proposition.
-/
abbrev isBaseAdicRational (B : ℕ) (x : ℝ) : Prop :=
  LambertDigits.Applications.Classical.IsBadicRational B x

/-- The binary Lambert sum X_A over positive indices in A, used in
Corollary and Erdos Problem 257; the index zero contributes zero.
-/
noncomputable abbrev lambertIndexSeries (A : Set ℕ) : ℝ :=
  LambertDigits.Applications.Classical.erdos257Series A

/-- The ideal Lambert series E_K(beta), summed over the actual nonzero
integral ideals, including the unit ideal, in Corollary.
-/
noncomputable abbrev idealLambertValue (K : Type u) [Field K] [NumberField K]
    (β : ℝ) : ℝ := LambertDigits.Applications.Classical.idealLambertValue K β

/-- The Gaussian lattice sum with its factor 1/4 in Corollary.
-/
noncomputable abbrev gaussianLatticeValue (β : ℝ) : ℝ :=
  LambertDigits.Applications.Classical.gaussianLatticeValue β

/-- The permitted integer parameters: epsilon=-1 with k>=1, or
epsilon=1 with k>=3, in Corollary.
-/
abbrev quadraticParameters (k ε : ℤ) : Prop :=
  LambertDigits.Pisot.Transfer.QuadraticParameters k ε

/-- The quadratic Pisot base (k+sqrt(k^2-4 epsilon))/2 in Corollary.
-/
noncomputable abbrev quadraticBase (k ε : ℤ) : ℝ :=
  LambertDigits.Pisot.Transfer.quadraticBeta k ε

/-- The recurrence U_0=0, U_1=1 and U_(n+2)=k U_(n+1)-epsilon U_n
in Corollary.
-/
abbrev quadraticU (k ε : ℤ) : ℕ → ℤ := LambertDigits.Pisot.Transfer.quadraticU k ε

/-- The recurrence V_0=2, V_1=k and V_(n+2)=k V_(n+1)-epsilon V_n
in Corollary.
-/
abbrev quadraticV (k ε : ℤ) : ℕ → ℤ := LambertDigits.Pisot.Transfer.quadraticV k ε

/-- The sum of 1/U_n over all positive n in Corollary.
-/
noncomputable abbrev quadraticUSeries (k ε : ℤ) : ℝ :=
  LambertDigits.Pisot.Transfer.quadraticUSeries k ε

/-- The sum of 1/V_n over all positive n in Corollary.
-/
noncomputable abbrev quadraticVSeries (k ε : ℤ) : ℝ :=
  LambertDigits.Pisot.Transfer.quadraticVSeries k ε

/-- The natural frequency of digit zero in the full greedy expansion,
including its finite integer prefix, in Corollary.
-/
noncomputable abbrev fullGreedyZeroFrequency (β x : ℝ) (N : ℕ) : ℝ :=
  LambertDigits.NumberFields.Galois.fullGreedyZeroNaturalFrequency β x N

/-- The natural proportion of consecutive Lucas reciprocal orbit pairs
outside an epsilon-neighborhood of zero, as used in Corollary.
-/
noncomputable abbrev lucasPairExceptionalFrequency (k : ℤ) (ε : ℝ) (N : ℕ) : ℝ :=
  LambertDigits.NumberFields.Galois.lucasPairBadFrequency k ε N

/-- The full greedy digit sequence of the absolute value, with its finite
integer prefix retained, as in Corollary.
-/
noncomputable abbrev fullGreedyDigits (β t : ℝ) : ℕ → ℕ :=
  LambertDigits.Pisot.Geometry.fullGreedyDigits β t

/-- The normalized absolute value below the radix point used to encode
the full greedy expansion in Corollary.
-/
noncomputable abbrev normalizedGreedyValue (β t : ℝ) : ℝ :=
  LambertDigits.Pisot.Geometry.normalizedValue β t

/-- The greedy cylinder of a finite word in the Parry system, as in
Corollary.
-/
noncomputable abbrev greedyCylinder (β : ℝ) (r : ℕ) (w : Fin r → ℕ) :=
  LambertDigits.Pisot.Geometry.greedyCylinder β r w

/-- The natural prefix frequency of a greedy word, as in Corollary.
-/
noncomputable abbrev greedyWordFrequency (β x : ℝ) (r : ℕ) (w : Fin r → ℕ)
    (N : ℕ) : ℝ := LambertDigits.Pisot.Geometry.greedyFrequency β x r w N

/-- The Parry probability measure defined by its normalized density,
including the index-zero summand, as in Corollary and Appendix.
-/
noncomputable abbrev parryMeasure (β : ℝ) := LambertDigits.Pisot.Geometry.parryMeasure β

/-- The natural frequency of digit one in the full golden-base expansion
in Corollary.
-/
noncomputable abbrev goldenOneFrequency (t : ℝ) (N : ℕ) : ℝ :=
  LambertDigits.Pisot.Transfer.goldenOneFrequency t N

/-- The natural frequency of a half-open rectangle in a fractional vector
orbit, as in Corollary.
-/
noncomputable abbrev fractionalBoxFrequency {q : ℕ} (y : ℕ → Fin q → ℝ)
    (a b : Fin q → ℝ) (N : ℕ) : ℝ :=
  LambertDigits.NumberFields.Quadratic.fractionalBoxFrequency y a b N

/-- The reciprocal U-series over positive indices in A, including thin
changes of a prime-index set, in Corollary.
-/
noncomputable abbrev reciprocalUSeriesOn (k ε : ℤ) (A : Set ℕ) : ℝ :=
  LambertDigits.Pisot.Twist.primeUSeries k ε A

/-- The reciprocal V-series over positive indices in A, including thin
changes of a prime-index set, in Corollary.
-/
noncomputable abbrev reciprocalVSeriesOn (k ε : ℤ) (A : Set ℕ) : ℝ :=
  LambertDigits.Pisot.Twist.primeVSeries k ε A

/-- The reciprocal Fibonacci sum over positive indices in A in
Corollary.
-/
noncomputable abbrev fibonacciReciprocalsOn (A : Set ℕ) : ℝ :=
  LambertDigits.Pisot.Twist.fibonacciPrimeSeries A

/-- The reciprocal Lucas sum over positive indices in A, with L_0=2
and L_1=1, in Corollary.
-/
noncomputable abbrev lucasReciprocalsOn (A : Set ℕ) : ℝ :=
  LambertDigits.Pisot.Twist.lucasPrimeSeries A

/-- The sum of 1/(beta^a+1) over positive indices in A in Corollary.
-/
noncomputable abbrev plusLambertOn (β : ℝ) (A : Set ℕ) : ℝ :=
  LambertDigits.Pisot.Twist.primePlusSeries β A

/-- The actual binary pure data of an ideal Lambert series of degree
2^s-1, with its full valuation and odd-part marks, in Corollary.
-/
noncomputable abbrev galoisBinaryData (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) : PartialPureData 2 s :=
  LambertDigits.NumberFields.Galois.galoisData K s (Nat.le_trans (by decide : 1 ≤ 2) hs) hdegree

/-- The unreflected original cylinder mass for a binary Galois series
in base 2^r, as in Corollary.
-/
noncomputable abbrev galoisBinaryWordMass (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] (s : ℕ) (hs : 2 ≤ s)
    (hdegree : Module.finrank ℚ K + 1 = 2 ^ s) (r ψ L v : ℕ) : ℝ :=
  LambertDigits.Partial.galoisBinaryWordMass K s hs hdegree r ψ L v

/-- The integers missed by n-v_2(g_K(n)) with all positive sources
retained, in Corollary.
-/
abbrev galoisBinaryEmptyHeight (K : Type u) [Field K] [NumberField K]
    (m : ℕ) : Prop := LambertDigits.Partial.galoisBinaryEmptyHeight K m

/-- The actual completely split rational primes of K outside the finite
ramified set, in Corollaries.
-/
noncomputable abbrev completelySplitPrimes (K : Type u) [Field K] [NumberField K] :=
  LambertDigits.Applications.Classical.idealCompletelySplitPrimes K

/-- The actual ternary pure data of any quadratic number field, including
its ramified factors; the Galois property follows from degree two (the corresponding statement).
-/
noncomputable abbrev quadraticIdealData (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 2) : PartialPureData 3 1 :=
  LambertDigits.Partial.quadraticIdealData K hdegree

/-- The original Gaussian ideal data in the ternary resonance of
Corollary, with the actual valuation and unit mark.
-/
noncomputable abbrev gaussianIdealData := LambertDigits.Partial.gaussianData

/-- The density of the indicated unit mark for the Gaussian ideal
coefficients; at mark one it is the constant enclosed in Corollary.
-/
noncomputable abbrev gaussianUnitDensity (u : ℕ) : ℝ :=
  LambertDigits.Partial.gaussianUnitDensity u

/-- The actual Galois ideal local factors at resonance d+1=c^t in
Corollary; this does not assert local purity for composite c.
-/
noncomputable abbrev galoisLocalFactors (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] (c t : ℕ)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) :=
  LambertDigits.Partial.galoisPrimeFactors K c t hdegree

/-- The pure data obtained by extracting the complete c-adic valuation
when c is prime and d+1=c^t, in Corollary.
-/
noncomputable abbrev galoisPrimeData (K : Type u) [Field K] [NumberField K]
    [IsGalois ℚ K] (c t : ℕ) (hc : Nat.Prime c) (ht : 1 ≤ t)
    (hdegree : Module.finrank ℚ K + 1 = c ^ t) : PartialPureData c t :=
  LambertDigits.Partial.galoisPrimeData K c t hc ht hdegree

/-- The named literature input of Lemma and Remark:
nonzero rational multiplication preserves integer-base normality in both
directions for every base B>=2 and every real x. This is the k=1 scalar
case of J. E. Maxfield, "Normal k-tuples", Pacific Journal of Mathematics
3 (1953), Theorem 6, pages 194-195, also applied to the reciprocal scalar.
It is a proposition parameter, not an added axiom or a supplied proof;
none of the 65 Appendix H statements takes it as a premise.
-/
abbrev RationalMultiplicationNormalTransfer : Prop :=
  LambertDigits.Applications.Extensions.RationalMultiplicationNormalTransfer

end LambertDigits
