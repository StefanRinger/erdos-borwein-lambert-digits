import LambertDigits.NumberFields.Binary.Law.ResonanceCompletion
import LambertDigits.NumberFields.Binary.Law.ResonanceLowerBounds
import LambertDigits.Binary.FiniteSources

/-! the actual weighted exponent and original mark are retained.
# Periodic approximation of the actual remainder marks and phases

The fully active completion is used only to read the same pair
`(U(n), (E(n)-r*n) mod t)`. As in the original type theorem, the capped type
excludes squares of all large primes. In particular, no equality of
heights or coefficients is assumed here.

The AP average uses the original initial weights and is exact simultaneously
for all allowed dilations and all source positions.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def literalMarkLabel (r n : ℕ) : ℤ × ℤ :=
  (d.unitMark n, ((d.exponent n : ℤ) - (r : ℤ) * n) % t)

theorem markPhasePeriod_pos (d : PartiallyActiveData c t) (r : ℕ) :
    0 < LambertDigits.Binary.phasePeriod r t := by
  have ht : 0 < t := lt_of_lt_of_le Nat.zero_lt_one d.one_le_t
  exact Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)

def residueMarkPredicate (_d : PartiallyActiveData c t) (r R γ φ : ℕ) (v : ℤ × ℤ) : Prop :=
  v.1 ≠ 0 ∧ v.1 % ((c ^ r) ^ R : ℕ) = γ ∧ v.2 = φ

def classTypePredicate (r R γ φ : ℕ) (T : LambertDigits.Binary.LocalType) : Prop :=
  d.residueMarkPredicate r R γ φ
    (LambertDigits.Binary.typePureLabel d.fullyActiveData r T)

theorem typePureLabel_eq_literalMarkLabel (r n : ℕ) :
    LambertDigits.Binary.typePureLabel d.fullyActiveData r
      (LambertDigits.Binary.sourceType d.fullyActiveFactors (LambertDigits.Binary.phasePeriod r t) n) =
        d.literalMarkLabel r n := by
  rw [LambertDigits.Binary.typePureLabel_source_eq, d.fully_active_unit_mark, d.fully_active_phase]
  rfl

theorem classTypePredicate_source (r R γ φ n : ℕ) :
    d.classTypePredicate r R γ φ
      (LambertDigits.Binary.sourceType d.fullyActiveFactors (LambertDigits.Binary.phasePeriod r t) n) ↔
      d.residueMarkPredicate r R γ φ (d.literalMarkLabel r n) := by
  unfold classTypePredicate
  rw [d.typePureLabel_eq_literalMarkLabel]

/-- The density of the actual residue class as an aggregation of the existing type theorem. -/
theorem classDensity_eq_typePredicateDensity (r R γ φ : ℕ) :
    d.classDensity r R γ φ =
      LambertDigits.Binary.typePredicateDensity d.fullyActiveFactors
        (LambertDigits.Binary.phasePeriod r t) (d.classTypePredicate r R γ φ) := by
  unfold classDensity LambertDigits.Resonance.ZeroBlocks.supportDensity LambertDigits.Binary.typePredicateDensity
  apply congrArg (fun f : ℕ → ℝ => Filter.liminf f atTop)
  funext N
  have hset : (Finset.Ioc 0 N).filter (fun n =>
      (if d.unitMark n ≠ 0 ∧ d.unitMark n % ((c ^ r) ^ R : ℕ) = γ ∧
        ((d.exponent n : ℤ) - (r : ℤ) * n) % t = φ then (1 : ℤ) else 0) ≠ 0) =
      (Finset.Ioc 0 N).filter (fun n => d.classTypePredicate r R γ φ
        (LambertDigits.Binary.sourceType d.fullyActiveFactors (LambertDigits.Binary.phasePeriod r t) n)) := by
    apply Finset.filter_congr
    intro n hn
    rw [d.classTypePredicate_source]
    simp [residueMarkPredicate, literalMarkLabel]
  simpa only [LambertDigits.Resonance.ZeroBlocks.supportProportion, LambertDigits.Binary.typePredicateProportion,
    LambertDigits.Resonance.ZeroBlocks.predicateProportion] using
      congrArg (fun F : Finset ℕ => (F.card : ℝ) / N) hset

/-- The remainder mark densities appearing in Γ are natural-density limits. -/
theorem classProportion_tendsto (r R γ φ : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => d.residueMarkPredicate r R γ φ (d.literalMarkLabel r n))) atTop
      (𝓝 (d.classDensity r R γ φ)) := by
  rw [d.classDensity_eq_typePredicateDensity]
  have hh := LambertDigits.Binary.typePredicateProportion_tendsto d.fullyActiveFactors
    (d.markPhasePeriod_pos r) (d.classTypePredicate r R γ φ)
  unfold LambertDigits.Binary.typePredicateProportion at hh
  simpa only [d.classTypePredicate_source] using hh

def periodicMarkLabel (r P k n : ℕ) : ℤ × ℤ :=
  LambertDigits.Binary.typePureLabel d.fullyActiveData r
    (LambertDigits.Binary.cappedSourceType d.fullyActiveFactors (LambertDigits.Binary.phasePeriod r t) P k n)

def markPeriod (_d : PartiallyActiveData c t) (r P k : ℕ) : ℕ :=
  LambertDigits.Binary.typeModulus (LambertDigits.Binary.phasePeriod r t) P k

theorem markPeriod_pos (r P k : ℕ) : 0 < d.markPeriod r P k :=
  LambertDigits.Binary.typeModulus_pos (d.markPhasePeriod_pos r) P k

theorem periodicMarkLabel_periodic (r P k : ℕ) :
    Function.Periodic (d.periodicMarkLabel r P k) (d.markPeriod r P k) := by
  intro n
  unfold periodicMarkLabel markPeriod
  rw [LambertDigits.Binary.cappedSourceType_periodic]

theorem periodicMarkLabel_eq_actual {r P k n : ℕ}
    (hn : 0 < n) (hS : ∀ p ∈ d.factors.S₀, p ≤ P)
    (hgood : ¬LambertDigits.Binary.badType P k n) :
    d.periodicMarkLabel r P k n = d.literalMarkLabel r n := by
  unfold periodicMarkLabel
  rw [← LambertDigits.Binary.sourceType_eq_cappedSourceType d.fullyActiveFactors hn hS hgood]
  exact d.typePureLabel_eq_literalMarkLabel r n

/-- Uniform error in every positive prefix, with the original square error. -/
theorem classProportion_capped_error (r R γ φ P k N : ℕ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    |LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => d.residueMarkPredicate r R γ φ (d.literalMarkLabel r n)) N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n)) N| ≤
      LambertDigits.Binary.badTypeError P k := by
  simpa only [LambertDigits.Binary.typePredicateProportion, d.classTypePredicate_source,
    classTypePredicate, periodicMarkLabel, d.typePureLabel_eq_literalMarkLabel] using
    LambertDigits.Binary.typePredicateProportion_capped_error d.fullyActiveFactors
      (LambertDigits.Binary.phasePeriod r t) P k (d.classTypePredicate r R γ φ) N hS

def cappedClassDensity (r R γ φ P k : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
    (fun n => d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n))
    (d.markPeriod r P k)

theorem cappedClassProportion_tendsto (r R γ φ P k : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n))) atTop
      (𝓝 (d.cappedClassDensity r R γ φ P k)) := by
  exact LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic _
    (d.markPeriod_pos r P k) (fun n => by rw [d.periodicMarkLabel_periodic r P k n])

theorem classDensity_capped_error (r R γ φ P k : ℕ)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    |d.classDensity r R γ φ - d.cappedClassDensity r R γ φ P k| ≤
      LambertDigits.Binary.badTypeError P k := by
  exact le_of_tendsto
    ((d.classProportion_tendsto r R γ φ).sub
      (d.cappedClassProportion_tendsto r R γ φ P k)).abs
    (Eventually.of_forall (fun N => d.classProportion_capped_error r R γ φ P k N hS))

/-- Truncation limit; the actual collision coefficient is attained. -/
theorem cappedClassDensity_tendsto (r R γ φ : ℕ) :
    Tendsto (fun P => d.cappedClassDensity r R γ φ P (2 * P)) atTop
      (𝓝 (d.classDensity r R γ φ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hdom : ∀ᶠ P : ℕ in atTop,
      |d.cappedClassDensity r R γ φ P (2 * P) - d.classDensity r R γ φ| ≤
        LambertDigits.Binary.badTypeError P (2 * P) := by
    filter_upwards [eventually_ge_atTop (d.factors.S₀.sup id)] with P hP
    rw [abs_sub_comm]
    exact d.classDensity_capped_error r R γ φ P (2 * P)
      (fun p hp => (Finset.le_sup (f := id) hp).trans hP)
  simpa only [Real.dist_eq] using
    squeeze_zero' (Eventually.of_forall (fun P => abs_nonneg
      (d.cappedClassDensity r R γ φ P (2 * P) - d.classDensity r R γ φ))) hdom
      LambertDigits.Binary.badTypeError_diagonal_tendsto_zero

theorem cappedClassDensity_nonneg (r R γ φ P k : ℕ) :
    0 ≤ d.cappedClassDensity r R γ φ P k := by
  unfold cappedClassDensity LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
  positivity

theorem cappedClassDensity_le_one (r R γ φ P k : ℕ) :
    d.cappedClassDensity r R γ φ P k ≤ 1 := by
  unfold cappedClassDensity LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
  apply (div_le_one (by exact_mod_cast d.markPeriod_pos r P k)).mpr
  have hh : ((Finset.range (d.markPeriod r P k)).filter
    (fun n => d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n))).card ≤
      d.markPeriod r P k := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_le (Finset.range (d.markPeriod r P k))
        (fun n => d.residueMarkPredicate r R γ φ (d.periodicMarkLabel r P k n)))
  exact_mod_cast hh

/-- Exact initial averages, uniform in q≤D(Y) and the source position j. -/
theorem cappedClass_initialMean_eventually_exact (r R γ φ P k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ q : ℕ, 0 < q → q ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y → ∀ j : ℕ,
      LambertDigits.Binary.FiniteEncoding.initialLabelMean Y q j
        (d.periodicMarkLabel r P k) (d.residueMarkPredicate r R γ φ) =
          d.cappedClassDensity r R γ φ P k := by
  simpa only [cappedClassDensity, LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average] using
    LambertDigits.Binary.FiniteEncoding.initialLabelMean_eventually_exact (d.markPeriod_pos r P k)
      (d.periodicMarkLabel r P k) (d.periodicMarkLabel_periodic r P k)
      (d.residueMarkPredicate r R γ φ)

/-- The periodic mark stays constant on the original initial fiber. -/
theorem periodicMarkLabel_source_restoration {r P k Q q n s : ℕ}
    (hq : 0 < q) (hqQ : q ∣ Q) (hperiod : d.markPeriod r P k ∣ Q / q)
    (hns : Nat.ModEq Q n s) (j : ℕ) :
    d.periodicMarkLabel r P k (LambertDigits.Arithmetic.Model.coverIndex q n + j) =
      d.periodicMarkLabel r P k (LambertDigits.Arithmetic.Model.coverIndex q s + j) :=
  LambertDigits.Binary.FiniteEncoding.periodicLabel_source_restoration hq hqQ hperiod hns _
    (d.periodicMarkLabel_periodic r P k) j

#print axioms classProportion_tendsto
#print axioms cappedClassDensity_tendsto
#print axioms cappedClass_initialMean_eventually_exact

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
