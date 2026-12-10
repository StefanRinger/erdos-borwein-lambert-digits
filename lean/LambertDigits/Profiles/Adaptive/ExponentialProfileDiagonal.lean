import LambertDigits.Profiles.Adaptive.LocalClass
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences

/-! # Rational extraction with the exponential envelope of the final paper

The diagonal compactness argument applies. Only the growth majorant changes; eventual compact-interval
monotonicity still permits arbitrary finite initial values.
-/

noncomputable section
open Filter Set Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 1.
Only eventual bounds at each rational and eventual monotonicity on each
fixed compact interval are required.
-/
structure ExponentialProfileSequence (F : ℕ → ℝ → ℤ) (C M : ℝ) : Prop where
  growth : ∀ q : ℚ, ∀ᶠ i : ℕ in atTop,
    |(F i (q : ℝ) : ℝ)| ≤ C * M ^ |(q : ℝ)|
  monotoneOnCompact : ∀ a b : ℝ, ∀ᶠ i : ℕ in atTop, MonotoneOn (F i) (Icc a b)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The rational limiting profile retains the literal exponential bound.
-/
structure RationalExponentialProfile (h : ℚ → ℤ) (C M : ℝ) : Prop where
  monotone : Monotone h
  growth : ∀ q : ℚ, |(h q : ℝ)| ≤ C * M ^ |(q : ℝ)|

/-- Paper: prop:bounded (Proposition F.33), Step 1.
An eventually bounded integer sequence has finite full range, including
all of its unrestricted finitely many early values.
-/
theorem finiteRangeOfEventuallyBoundedIntegers (u : ℕ → ℤ) (R : ℝ)
    (hu : ∀ᶠ i : ℕ in atTop, |(u i : ℝ)| ≤ R) :
    (Set.range u).Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu
  let E : Set ℤ := Set.range (fun k : Fin N => u k) ∪ Icc ⌈-R⌉ ⌊R⌋
  have hE : E.Finite := (Set.finite_range _).union (Set.finite_Icc _ _)
  apply hE.subset
  rintro z ⟨i, rfl⟩
  by_cases hi : i < N
  · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
  · have hb := abs_le.mp (hN i (Nat.le_of_not_gt hi))
    exact Or.inr ⟨Int.ceil_le.mpr hb.1, Int.le_floor.mpr hb.2⟩

/-- Paper: prop:bounded (Proposition F.33), Step 1.
Countable product compactness extracts one subsequence that eventually
stabilizes at every rational point.
-/
theorem rationalDiagonalSubsequence {F : ℕ → ℝ → ℤ} {C M : ℝ}
    (hF : ExponentialProfileSequence F C M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ h : ℚ → ℤ,
      ∀ q : ℚ, ∀ᶠ i : ℕ in atTop, F (σ i) (q : ℝ) = h q := by
  have hcompact : IsCompact
      {h : ℚ → ℤ | ∀ q : ℚ, h q ∈ Set.range (fun i : ℕ => F i (q : ℝ))} :=
    isCompact_pi_infinite fun q =>
      (finiteRangeOfEventuallyBoundedIntegers (fun i : ℕ => F i (q : ℝ))
        (C * M ^ |(q : ℝ)|) (hF.growth q)).isCompact
  obtain ⟨h, _hh, σ, hσ, hconv⟩ := hcompact.tendsto_subseq
    (x := fun i : ℕ => fun q : ℚ => F i (q : ℝ)) (fun i q => ⟨i, rfl⟩)
  refine ⟨σ, hσ, h, ?_⟩
  intro q
  have hq := tendsto_pi_nhds.mp hconv q
  simpa only [Function.comp_apply, nhds_discrete, Filter.tendsto_pure] using hq

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The rational diagonal limit is monotone and preserves the same constants.
-/
theorem rationalDiagonalLimitProfile {F : ℕ → ℝ → ℤ} {C M : ℝ}
    (hF : ExponentialProfileSequence F C M) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {h : ℚ → ℤ}
    (heq : ∀ q : ℚ, ∀ᶠ i : ℕ in atTop, F (σ i) (q : ℝ) = h q) :
    RationalExponentialProfile h C M := by
  constructor
  · intro a b hab
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hm := hσ.tendsto_atTop.eventually (hF.monotoneOnCompact (a : ℝ) (b : ℝ))
    have he : ∀ᶠ i : ℕ in atTop, h a ≤ h b := by
      filter_upwards [heq a, heq b, hm] with i ha hb hi
      rw [← ha, ← hb]
      exact hi ⟨le_rfl, habR⟩ ⟨habR, le_rfl⟩ habR
    obtain ⟨i, hi⟩ := he.exists
    exact hi
  · intro q
    have hb := hσ.tendsto_atTop.eventually (hF.growth q)
    obtain ⟨i, hi⟩ := ((heq q).and hb).exists
    rw [← hi.1]
    exact hi.2

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The complete rational extraction with the final paper's exponential envelope.
-/
theorem extractRationalExponentialProfile {F : ℕ → ℝ → ℤ} {C M : ℝ}
    (hF : ExponentialProfileSequence F C M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ h : ℚ → ℤ,
      RationalExponentialProfile h C M ∧
      ∀ q : ℚ, ∀ᶠ i : ℕ in atTop, F (σ i) (q : ℝ) = h q := by
  obtain ⟨σ, hσ, h, heq⟩ := rationalDiagonalSubsequence hF
  exact ⟨σ, hσ, h, rationalDiagonalLimitProfile hF hσ heq, heq⟩

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.finiteRangeOfEventuallyBoundedIntegers
#print axioms LambertDigits.Profiles.Adaptive.rationalDiagonalSubsequence
#print axioms LambertDigits.Profiles.Adaptive.rationalDiagonalLimitProfile
#print axioms LambertDigits.Profiles.Adaptive.extractRationalExponentialProfile
