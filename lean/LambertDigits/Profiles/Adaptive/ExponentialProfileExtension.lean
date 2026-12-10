import LambertDigits.Profiles.Adaptive.ExponentialProfileDiagonal
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Topology.Order.DenselyOrdered

/-! # The right-continuous integer extension of the rational limit profile -/

noncomputable section
open Filter Set Real
open scoped Classical Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
def rightProfileValues (h : ℚ → ℤ) (x : ℝ) : Set ℤ :=
  {z | ∃ q : ℚ, x < (q : ℝ) ∧ h q = z}

/-- Paper: prop:bounded (Proposition F.33), Step 1, the literal right infimum.
-/
def rightProfileExtension (h : ℚ → ℤ) (x : ℝ) : ℤ := sInf (rightProfileValues h x)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The final paper uses an exponential growth envelope for the limit profile.
-/
structure ExponentialLimitProfile (g : ℝ → ℤ) (C M : ℝ) : Prop where
  monotone : Monotone g
  rightContinuous : ∀ x : ℝ, ContinuousWithinAt g (Ici x) x
  growth : ∀ x : ℝ, |(g x : ℝ)| ≤ C * M ^ |x|
  countableDiscontinuities : Set.Countable {x : ℝ | ¬ ContinuousAt g x}

/-- Paper: prop:bounded (Proposition F.33), Step 1.
Exact local stabilization, including the complete closed constant interval.
-/
def StabilizesOnConstantIntervals (F : ℕ → ℝ → ℤ) (σ : ℕ → ℕ) (g : ℝ → ℤ) : Prop :=
  ∀ a b : ℝ, a ≤ b → ContinuousAt g a → ContinuousAt g b → g a = g b →
    ∀ᶠ i : ℕ in atTop, ∀ x ∈ Icc a b, F (σ i) x = g x

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rightProfileValuesNonempty (h : ℚ → ℤ) (x : ℝ) :
    (rightProfileValues h x).Nonempty := by
  obtain ⟨q, hq⟩ := exists_rat_gt x
  exact ⟨h q, q, hq, rfl⟩

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rightProfileValuesBoundedBelow {h : ℚ → ℤ} (hm : Monotone h) (x : ℝ) :
    BddBelow (rightProfileValues h x) := by
  obtain ⟨p, hp⟩ := exists_rat_lt x
  refine ⟨h p, ?_⟩
  rintro z ⟨q, hq, rfl⟩
  exact hm (by exact_mod_cast (hp.trans hq).le)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The integer infimum is finite and attained at a rational point to the right.
-/
theorem rightProfileExtensionMinimum {h : ℚ → ℤ} (hm : Monotone h) (x : ℝ) :
    ∃ q : ℚ, x < (q : ℝ) ∧ h q = rightProfileExtension h x :=
  Int.csInf_mem (rightProfileValuesNonempty h x) (rightProfileValuesBoundedBelow hm x)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rightProfileExtensionLeRational {h : ℚ → ℤ} (hm : Monotone h)
    {x : ℝ} {q : ℚ} (hxq : x < (q : ℝ)) : rightProfileExtension h x ≤ h q :=
  csInf_le (rightProfileValuesBoundedBelow hm x) ⟨q, hxq, rfl⟩

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rationalLeRightProfileExtension {h : ℚ → ℤ} (hm : Monotone h)
    {q : ℚ} {x : ℝ} (hqx : (q : ℝ) ≤ x) : h q ≤ rightProfileExtension h x := by
  apply le_csInf (rightProfileValuesNonempty h x)
  rintro z ⟨r, hr, rfl⟩
  exact hm (by exact_mod_cast (hqx.trans_lt hr).le)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rightProfileExtensionMonotone {h : ℚ → ℤ} (hm : Monotone h) :
    Monotone (rightProfileExtension h) := by
  intro x y hxy
  apply csInf_le_csInf (rightProfileValuesBoundedBelow hm x)
    (rightProfileValuesNonempty h y)
  rintro z ⟨q, hq, hz⟩
  exact ⟨q, hxy.trans_lt hq, hz⟩

/-- Paper: prop:bounded (Proposition F.33), Step 1.
Integer-valued monotonicity makes the right extension locally constant on the right.
-/
theorem rightProfileExtensionLocallyConstantRight {h : ℚ → ℤ} (hm : Monotone h) (x : ℝ) :
    ∃ q : ℚ, x < (q : ℝ) ∧
      ∀ y ∈ Ico x (q : ℝ), rightProfileExtension h y = rightProfileExtension h x := by
  obtain ⟨q, hq, heq⟩ := rightProfileExtensionMinimum hm x
  refine ⟨q, hq, ?_⟩
  intro y hy
  exact le_antisymm ((rightProfileExtensionLeRational hm hy.2).trans_eq heq)
    (rightProfileExtensionMonotone hm hy.1)

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rightProfileExtensionRightContinuous {h : ℚ → ℤ} (hm : Monotone h) (x : ℝ) :
    ContinuousWithinAt (rightProfileExtension h) (Ici x) x := by
  obtain ⟨q, hq, hconst⟩ := rightProfileExtensionLocallyConstantRight hm x
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Ico_mem_nhdsGE hq] with y hy
  exact hconst y hy

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The continuous exponential majorant passes to the real extension without
enlarging either constant.
-/
theorem rightProfileExtensionGrowth {h : ℚ → ℤ} {C M : ℝ}
    (hh : RationalExponentialProfile h C M) (hM : 0 < M) (x : ℝ) :
    |(rightProfileExtension h x : ℝ)| ≤ C * M ^ |x| := by
  have hcont : Continuous (fun y : ℝ => C * M ^ |y|) :=
    continuous_const.mul ((Real.continuous_const_rpow hM.ne').comp continuous_abs)
  apply abs_le.mpr
  constructor
  · apply le_of_not_gt
    intro hbad
    have hb : C * M ^ |x| < -(rightProfileExtension h x : ℝ) := by linarith
    have he : ∀ᶠ y : ℝ in 𝓝 x, C * M ^ |y| < -(rightProfileExtension h x : ℝ) :=
      hcont.continuousAt.eventually (Iio_mem_nhds hb)
    obtain ⟨a, b, hx, hab⟩ := he.exists_Ioo_subset
    obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hx.1
    have hqR := hab ⟨haq, hqx.trans hx.2⟩
    change C * M ^ |(q : ℝ)| < -(rightProfileExtension h x : ℝ) at hqR
    have hlow := (abs_le.mp (hh.growth q)).1
    have horder : (h q : ℝ) ≤ (rightProfileExtension h x : ℝ) := by
      exact_mod_cast rationalLeRightProfileExtension hh.monotone hqx.le
    linarith
  · apply le_of_not_gt
    intro hbad
    have he : ∀ᶠ y : ℝ in 𝓝 x, C * M ^ |y| < (rightProfileExtension h x : ℝ) :=
      hcont.continuousAt.eventually (Iio_mem_nhds hbad)
    obtain ⟨a, b, hx, hab⟩ := he.exists_Ioo_subset
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hx.2
    have hqR := hab ⟨hx.1.trans hxq, hqb⟩
    change C * M ^ |(q : ℝ)| < (rightProfileExtension h x : ℝ) at hqR
    have hupp := (abs_le.mp (hh.growth q)).2
    have horder : (rightProfileExtension h x : ℝ) ≤ (h q : ℝ) := by
      exact_mod_cast rightProfileExtensionLeRational hh.monotone hxq
    linarith

/-- Paper: prop:bounded (Proposition F.33), Step 1.
All literal properties of the limiting integer step profile.
-/
theorem rightProfileExtensionLimitProfile {h : ℚ → ℤ} {C M : ℝ}
    (hh : RationalExponentialProfile h C M) (hM : 0 < M) :
    ExponentialLimitProfile (rightProfileExtension h) C M :=
  ⟨rightProfileExtensionMonotone hh.monotone,
    rightProfileExtensionRightContinuous hh.monotone,
    rightProfileExtensionGrowth hh hM,
    (rightProfileExtensionMonotone hh.monotone).countable_not_continuousAt⟩

/-- Paper: prop:bounded (Proposition F.33), Step 1.
-/
theorem rationalProfileOnConstantInterval {h : ℚ → ℤ} (hm : Monotone h)
    {a b x : ℝ}
    (hconst : ∀ y ∈ Ioo a b, rightProfileExtension h y = rightProfileExtension h x)
    {q : ℚ} (hq : (q : ℝ) ∈ Ioo a b) : h q = rightProfileExtension h x := by
  apply le_antisymm
  · exact (rationalLeRightProfileExtension hm (le_refl (q : ℝ))).trans_eq (hconst _ hq)
  · obtain ⟨y, hay, hyq⟩ := exists_between hq.1
    rw [← hconst y ⟨hay, hyq.trans hq.2⟩]
    exact rightProfileExtensionLeRational hm hyq

/-- Paper: prop:bounded (Proposition F.33), Step 1.
At every continuity point, genuine rational brackets have the same value,
even though the rational limit need not agree at a jump itself.
-/
theorem rightProfileExtensionRationalBracket {h : ℚ → ℤ} (hm : Monotone h)
    {x : ℝ} (hx : ContinuousAt (rightProfileExtension h) x) :
    ∃ p q : ℚ, (p : ℝ) < x ∧ x < (q : ℝ) ∧
      h p = rightProfileExtension h x ∧ h q = rightProfileExtension h x := by
  have he : ∀ᶠ y : ℝ in 𝓝 x, rightProfileExtension h y = rightProfileExtension h x := by
    simpa only [ContinuousAt, nhds_discrete, Filter.tendsto_pure] using hx
  obtain ⟨a, b, hab, hconst⟩ := he.exists_Ioo_subset
  obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hab.1
  obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hab.2
  refine ⟨p, q, hpx, hxq, ?_, ?_⟩
  · exact rationalProfileOnConstantInterval hm hconst ⟨hap, hpx.trans hab.2⟩
  · exact rationalProfileOnConstantInterval hm hconst ⟨hab.1.trans hxq, hqb⟩

/-- Paper: prop:bounded (Proposition F.33), Step 1.
The actual diagonal profiles eventually agree on each complete constant
interval with continuity endpoints.
-/
theorem rightProfileExtensionStabilizes {F : ℕ → ℝ → ℤ} {C M : ℝ}
    (hF : ExponentialProfileSequence F C M) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {h : ℚ → ℤ} (hm : Monotone h)
    (heq : ∀ q : ℚ, ∀ᶠ i : ℕ in atTop, F (σ i) (q : ℝ) = h q) :
    StabilizesOnConstantIntervals F σ (rightProfileExtension h) := by
  intro a b hab ha hb hequal
  obtain ⟨p, _qa, hpa, _haq, hp, _hqa⟩ := rightProfileExtensionRationalBracket hm ha
  obtain ⟨_pb, q, _hpb, hbq, _hpb', hq⟩ := rightProfileExtensionRationalBracket hm hb
  have hpq : (p : ℝ) ≤ (q : ℝ) := hpa.le.trans (hab.trans hbq.le)
  have hmon := hσ.tendsto_atTop.eventually (hF.monotoneOnCompact (p : ℝ) (q : ℝ))
  filter_upwards [heq p, heq q, hmon] with i hip hiq hmi
  intro x hx
  have hpx : (p : ℝ) ≤ x := hpa.le.trans hx.1
  have hxq : x ≤ (q : ℝ) := hx.2.trans hbq.le
  have hl : h p ≤ F (σ i) x := by
    rw [← hip]
    exact hmi ⟨le_rfl, hpq⟩ ⟨hpx, hxq⟩ hpx
  have hu : F (σ i) x ≤ h q := by
    rw [← hiq]
    exact hmi ⟨hpx, hxq⟩ ⟨hpq, le_rfl⟩ hxq
  have hix : F (σ i) x = rightProfileExtension h a := by
    apply le_antisymm
    · exact hu.trans_eq (hq.trans hequal.symm)
    · exact hp ▸ hl
  have hgx : rightProfileExtension h x = rightProfileExtension h a :=
    le_antisymm ((rightProfileExtensionMonotone hm hx.2).trans_eq hequal.symm)
      (rightProfileExtensionMonotone hm hx.1)
  exact hix.trans hgx.symm

/-- Paper: prop:bounded (Proposition F.33), Step 1.
Complete general limit-profile extraction with the unchanged exponential
majorant and exact local stabilization.
-/
theorem extractExponentialLimitProfile {F : ℕ → ℝ → ℤ} {C M : ℝ}
    (hF : ExponentialProfileSequence F C M) (hM : 0 < M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : ℝ → ℤ,
      ExponentialLimitProfile g C M ∧ StabilizesOnConstantIntervals F σ g := by
  obtain ⟨σ, hσ, h, hh, heq⟩ := extractRationalExponentialProfile hF
  exact ⟨σ, hσ, rightProfileExtension h, rightProfileExtensionLimitProfile hh hM,
    rightProfileExtensionStabilizes hF hσ hh.monotone heq⟩

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.rightProfileValuesNonempty
#print axioms LambertDigits.Profiles.Adaptive.rightProfileValuesBoundedBelow
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionMinimum
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionLeRational
#print axioms LambertDigits.Profiles.Adaptive.rationalLeRightProfileExtension
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionMonotone
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionLocallyConstantRight
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionRightContinuous
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionGrowth
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionLimitProfile
#print axioms LambertDigits.Profiles.Adaptive.rationalProfileOnConstantInterval
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionRationalBracket
#print axioms LambertDigits.Profiles.Adaptive.rightProfileExtensionStabilizes
#print axioms LambertDigits.Profiles.Adaptive.extractExponentialLimitProfile
