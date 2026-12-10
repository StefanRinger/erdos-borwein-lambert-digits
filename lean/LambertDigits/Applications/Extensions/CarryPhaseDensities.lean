
import LambertDigits.Applications.Extensions.CarryPhaseTypeLabels

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.Applications.Extensions
open LambertDigits.Binary
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact positive-prefix
counts for the literal mark and source phase. -/
theorem d4MarkProportionEqType (u a N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => d4UnitMark n = u ∧
      ((d4Exponent n : ℤ) - (n : ℤ)) % 2 = (a : ℤ) % 2) N =
    typePredicateProportion d4Data 2
      (fun T => d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2) N := by
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion typePredicateProportion
  apply congrArg (fun F : Finset ℕ => (F.card : ℝ) / N)
  ext n
  simp only [mem_filter]
  constructor
  · intro hn
    refine ⟨hn.1, ?_⟩
    rw [d4UnitMarkType n (mem_Ioc.mp hn.1).1,
      d4PhaseType n (mem_Ioc.mp hn.1).1] at hn
    exact hn.2
  · intro hn
    refine ⟨hn.1, ?_⟩
    rw [d4UnitMarkType n (mem_Ioc.mp hn.1).1,
      d4PhaseType n (mem_Ioc.mp hn.1).1]
    exact hn.2

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal support-density
term agrees with its actual countable-type event. -/
theorem d4MarkDensityEqTypePredicate (u a : ℕ) :
    d4MarkDensity u a = typePredicateDensity d4Data 2
      (fun T => d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2) := by
  unfold d4MarkDensity LambertDigits.Resonance.ZeroBlocks.supportDensity typePredicateDensity
  congr 1
  funext N
  rw [← d4MarkProportionEqType]
  unfold LambertDigits.Resonance.ZeroBlocks.supportProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  apply congrArg (fun F : Finset ℕ => (F.card : ℝ) / N)
  ext n
  simp

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual joint mark
and source-phase event has its ordinary natural density. -/
theorem d4MarkProportionTendsto (u a : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => d4UnitMark n = u ∧
      ((d4Exponent n : ℤ) - (n : ℤ)) % 2 = (a : ℤ) % 2)) atTop
      (𝓝 (d4MarkDensity u a)) := by
  rw [d4MarkDensityEqTypePredicate]
  have he : LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => d4UnitMark n = u ∧
      ((d4Exponent n : ℤ) - (n : ℤ)) % 2 = (a : ℤ) % 2) =
      typePredicateProportion d4Data 2
        (fun T => d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2) :=
    funext (d4MarkProportionEqType u a)
  rw [he]
  exact typePredicateProportion_tendsto d4Data (by norm_num) _

/-- Paper: prop:carry-phase-d4 (Proposition D.2), exact mass formula over
the full countable type space, with no prime or valuation cutoff. -/
theorem d4MarkDensityEqTypes (u a : ℕ) :
    d4MarkDensity u a = ∑' T : LocalType,
      if d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2
      then typeDensity d4Data 2 T else 0 := by
  rw [d4MarkDensityEqTypePredicate, typePredicateDensity_eq_tsum d4Data (by norm_num)]
  congr 1
  funext T
  by_cases h : d4TypeUnit T = u ∧ d4TypePhase T = (a : ℤ) % 2 <;> simp [h]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), all actual mark masses
are nonnegative. -/
theorem d4MarkDensityNonnegative (u a : ℕ) : 0 ≤ d4MarkDensity u a := by
  rw [d4MarkDensityEqTypes]
  apply tsum_nonneg
  intro T
  split_ifs
  · exact typeDensity_nonneg d4Data 2 T
  · exact le_rfl

/-- Paper: prop:carry-phase-d4 (Proposition D.2), all odd-unit fibers in
one source phase aggregate to the literal type-phase event. This is the
full mass identity; it does not assert an Euler-product evaluation. -/
theorem d4ParityMassEqTypePredicate (a : ℕ) :
    d4ParityMass a = typePredicateDensity d4Data 2
      (fun T => d4TypePhase T = (a : ℤ) % 2) := by
  let f : LocalType → ℝ := fun T =>
    if d4TypePhase T = (a : ℤ) % 2 then typeDensity d4Data 2 T else 0
  have hf : Summable f := by
    convert typeDensity_predicate_summable d4Data (q := 2) (by norm_num)
      (fun T => d4TypePhase T = (a : ℤ) % 2) using 1
    funext T
    by_cases h : d4TypePhase T = (a : ℤ) % 2 <;> simp [f, h]
  have hsum := hf.hasSum.tsum_fiberwise d4TypeUnit
  have hfiber (u : ℕ) : (∑' T : d4TypeUnit ⁻¹' {u}, f T) = d4MarkDensity u a := by
    rw [d4MarkDensityEqTypes, _root_.tsum_subtype]
    apply tsum_congr
    intro T
    by_cases hu : d4TypeUnit T = u <;>
      by_cases ha : d4TypePhase T = (a : ℤ) % 2 <;>
      simp [f, Set.mem_preimage, Set.mem_singleton_iff, hu, ha]
  have he : (∑' u : ℕ, d4MarkDensity u a) = ∑' T : LocalType, f T := by
    simpa only [hfiber] using hsum.tsum_eq
  rw [d4ParityMass, he, typePredicateDensity_eq_tsum d4Data (by norm_num)]
  apply tsum_congr
  intro T
  by_cases h : d4TypePhase T = (a : ℤ) % 2 <;> simp [f, h]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full phase-mass sum
converges; no totalized divergent sum is used. -/
theorem d4MarkDensitySummable (a : ℕ) : Summable (fun u : ℕ => d4MarkDensity u a) := by
  let f : LocalType → ℝ := fun T =>
    if d4TypePhase T = (a : ℤ) % 2 then typeDensity d4Data 2 T else 0
  have hf : Summable f := by
    convert typeDensity_predicate_summable d4Data (q := 2) (by norm_num)
      (fun T => d4TypePhase T = (a : ℤ) % 2) using 1
    funext T
    by_cases h : d4TypePhase T = (a : ℤ) % 2 <;> simp [f, h]
  have hsum := hf.hasSum.tsum_fiberwise d4TypeUnit
  have hfiber (u : ℕ) : (∑' T : d4TypeUnit ⁻¹' {u}, f T) = d4MarkDensity u a := by
    rw [d4MarkDensityEqTypes, _root_.tsum_subtype]
    apply tsum_congr
    intro T
    by_cases hu : d4TypeUnit T = u <;>
      by_cases ha : d4TypePhase T = (a : ℤ) % 2 <;>
      simp [f, Set.mem_preimage, Set.mem_singleton_iff, hu, ha]
  simpa only [hfiber] using hsum.summable

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.d4MarkProportionEqType
#print axioms LambertDigits.Applications.Extensions.d4MarkDensityEqTypePredicate
#print axioms LambertDigits.Applications.Extensions.d4MarkProportionTendsto
#print axioms LambertDigits.Applications.Extensions.d4MarkDensityEqTypes
#print axioms LambertDigits.Applications.Extensions.d4MarkDensityNonnegative
#print axioms LambertDigits.Applications.Extensions.d4ParityMassEqTypePredicate
#print axioms LambertDigits.Applications.Extensions.d4MarkDensitySummable
