import LambertDigits.Partial.GaussianUnitValuations
import LambertDigits.Partial.GaussianUnitDensity
import LambertDigits.Binary.TypeDensityMoment

/-! # Arithmetic truncation of the literal Gaussian unit-one event

The original natural density is reached by periodic tests of the exact
capped valuations. The only discarded integers are the already bounded
large-square and high-prime-power exceptions.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology NumberField
namespace LambertDigits.Partial

private theorem gaussianUnitAllowedZero (p : ℕ) : gaussianUnitExponentAllowed p 0 := by
  unfold gaussianUnitExponentAllowed
  split_ifs
  · exact ⟨0, by decide⟩
  · omega
  · exact ⟨0, Or.inl (by decide)⟩

private theorem gaussianUnitAllowedSquarefree {p v : ℕ} (hp : p ≠ 2) (hv : v ≤ 1) :
    gaussianUnitExponentAllowed p v := by
  unfold gaussianUnitExponentAllowed
  rw [if_neg hp]
  split_ifs
  · exact hv
  · refine ⟨0, ?_⟩
    norm_num
    omega

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual unit-one event expressed over all rational primes.
-/
theorem gaussianUnitOneIffAllPrimes {n : ℕ} (hn : 0 < n) :
    ordCompl[3] (idealDivisorCount GaussianNumberField n) = 1 ↔
      ∀ p : ℕ, p.Prime → gaussianUnitExponentAllowed p (n.factorization p) := by
  rw [gaussianUnitOneIffPrimeFactors hn]
  constructor
  · intro h p hp
    by_cases hmem : p ∈ n.primeFactors
    · exact h p hmem
    · have hzero : n.factorization p = 0 := by
        exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hmem)
      rw [hzero]
      exact gaussianUnitAllowedZero p
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp)

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual finite capped prime tests used in the CRT computation.
-/
def gaussianUnitCappedPredicate (P k n : ℕ) : Prop :=
  ∀ p ∈ P.primesLE, gaussianUnitExponentAllowed p
    (LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
outside the literal arithmetic bad set the finite tests equal the original event.
-/
theorem gaussianUnitCappedEqActual {P k n : ℕ} (hP : 2 ≤ P) (hn : 0 < n)
    (hgood : ¬LambertDigits.Binary.badType P k n) :
    gaussianUnitCappedPredicate P k n ↔
      ordCompl[3] (idealDivisorCount GaussianNumberField n) = 1 := by
  rw [gaussianUnitOneIffAllPrimes hn]
  have hcap : ∀ p ∈ P.primesLE,
      LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n = n.factorization p := by
    intro p hp
    exact LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_factorization
      (Nat.prime_of_mem_primesLE hp) hn.ne' (by omega)
      (fun hdiv => hgood (Or.inr ⟨p, hp, hdiv⟩))
  constructor
  · intro h p hp
    by_cases hsmall : p ≤ P
    · have hmem := Nat.mem_primesLE.mpr ⟨hsmall, hp⟩
      simpa only [hcap p hmem] using h p hmem
    · have hv : n.factorization p ≤ 1 := by
        by_contra hv
        exact hgood (Or.inl ⟨p, hp, by omega,
          (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)⟩)
      exact gaussianUnitAllowedSquarefree (by omega) hv
  · intro h p hp
    rw [hcap p hp]
    exact h p (Nat.prime_of_mem_primesLE hp)

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the finite capped event is genuinely periodic, including the zero residue.
-/
theorem gaussianUnitCappedPeriodic (P k : ℕ) :
    ∀ n : ℕ, gaussianUnitCappedPredicate P k
      (n + ∏ p ∈ P.primesLE, p ^ (k + 1)) ↔ gaussianUnitCappedPredicate P k n := by
  intro n
  unfold gaussianUnitCappedPredicate
  apply forall₂_congr
  intro p hp
  rw [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq
    (dvd_prod_of_mem (fun p => p ^ (k + 1)) hp)
    (show Nat.ModEq (∏ p ∈ P.primesLE, p ^ (k + 1))
      (n + ∏ p ∈ P.primesLE, p ^ (k + 1)) n by simp [Nat.ModEq])]

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact finite residue probability of the capped event.
-/
def gaussianUnitCappedDensity (P k : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity (gaussianUnitCappedPredicate P k)
    (∏ p ∈ P.primesLE, p ^ (k + 1))

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the finite capped residue probability is its actual natural density.
-/
theorem gaussianUnitCappedNatural (P k : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (gaussianUnitCappedPredicate P k))
      atTop (𝓝 (gaussianUnitCappedDensity P k)) := by
  exact LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic _
    (Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _))
    (gaussianUnitCappedPeriodic P k)

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
uniform arithmetic truncation error for the original positive-prefix proportions.
-/
theorem gaussianUnitCappedPrefixError (P k N : ℕ) (hP : 2 ≤ P) :
    |LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => ordCompl[3] (idealDivisorCount GaussianNumberField n) = 1) N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (gaussianUnitCappedPredicate P k) N| ≤
      LambertDigits.Binary.badTypeError P k := by
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => ordCompl[3] (idealDivisorCount GaussianNumberField n) = 1)
    (gaussianUnitCappedPredicate P k) (LambertDigits.Binary.badType P k)
    (fun n hn hgood => (gaussianUnitCappedEqActual hP (mem_Ioc.mp hn).1 hgood).symm)
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hNabs]
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    (LambertDigits.Binary.badType_prefix_mean_le P k N)

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the original unit density differs from the finite CRT probability by the exact bad-set bound.
-/
theorem gaussianUnitCappedDensityError (P k : ℕ) (hP : 2 ≤ P) :
    |gaussianUnitDensity 1 - gaussianUnitCappedDensity P k| ≤
      LambertDigits.Binary.badTypeError P k := by
  exact le_of_tendsto ((gaussianUnitDensityNatural 1).sub
    (gaussianUnitCappedNatural P k)).abs
    (Eventually.of_forall (fun N => gaussianUnitCappedPrefixError P k N hP))

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the diagonal finite capped CRT probabilities converge to the literal original density.
-/
theorem gaussianUnitCappedDensityTendsto :
    Tendsto (fun P => gaussianUnitCappedDensity P (2 * P)) atTop
      (𝓝 (gaussianUnitDensity 1)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound : ∀ᶠ P : ℕ in atTop,
      |gaussianUnitCappedDensity P (2 * P) - gaussianUnitDensity 1| ≤
        LambertDigits.Binary.badTypeError P (2 * P) := by
    filter_upwards [eventually_ge_atTop 2] with P hP
    rw [abs_sub_comm]
    exact gaussianUnitCappedDensityError P (2 * P) hP
  simpa only [Real.dist_eq] using squeeze_zero'
    (Eventually.of_forall (fun P => abs_nonneg
      (gaussianUnitCappedDensity P (2 * P) - gaussianUnitDensity 1))) hbound
    LambertDigits.Binary.badTypeError_diagonal_tendsto_zero

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitOneIffAllPrimes
#print axioms LambertDigits.Partial.gaussianUnitCappedEqActual
#print axioms LambertDigits.Partial.gaussianUnitCappedPeriodic
#print axioms LambertDigits.Partial.gaussianUnitCappedNatural
#print axioms LambertDigits.Partial.gaussianUnitCappedPrefixError
#print axioms LambertDigits.Partial.gaussianUnitCappedDensityError
#print axioms LambertDigits.Partial.gaussianUnitCappedDensityTendsto
