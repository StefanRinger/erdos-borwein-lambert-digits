import LambertDigits.MultiValue.Model.Class
import LambertDigits.MultiValue.Model.IndependentMass
import LambertDigits.MultiValue.Model.Normality
import LambertDigits.MultiValue.Model.Dichotomy
import LambertDigits.MultiValuePisot

/-! # Several prime-class values
-/

noncomputable section
open scoped Classical
namespace LambertDigits

/-- the complete local datum of a finite family of
active prime-class values, including the actual signed exceptional factors.
-/
abbrev MultiValueDatum {r : ℕ} (a : Fin r → ℕ) := LambertDigits.MultiValue.Model.MultiValueData a

/-- the corrected class M-sharp, with the original
local growth conditions and divergence of the full active prime union.
-/
abbrev isMultiValueMultiplicative {r : ℕ} (a : Fin r → ℕ) (g : ℕ → ℤ) : Prop :=
  LambertDigits.MultiValue.Model.IsMultiValue a g

/-- the combined mass of all independent
active values has a fixed positive eventual share of the total mass.
-/
abbrev hasIndependentMultiValueMass {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueDatum a) (B : ℕ) : Prop := d.HasIndependentMassShare B

/-- for one value the new class is exactly the original
extended multiplicative class. The right-hand type is the definition
underlying `LambertDigits.isExtendedMultiplicative`.
-/
theorem multi_value_singleton_iff_extended {a : ℕ} {g : ℕ → ℤ} :
    isMultiValueMultiplicative (fun _ : Fin 1 => a) g ↔
      LambertDigits.Normality.Divergence.IsMStarDiv a g := LambertDigits.MultiValue.Model.isMultiValue_singleton_iff

/-- classes carrying the same value may be merged,
with every coefficient and exceptional local factor preserved.
-/
theorem extended_multiplicative_of_constant_multi_values
    {r c : ℕ} {a : Fin r → ℕ} {g : ℕ → ℤ} (hc : 2 ≤ c)
    (hvalue : ∀ b, a b = c) (hg : isMultiValueMultiplicative a g) :
    LambertDigits.Normality.Divergence.IsMStarDiv c g := LambertDigits.MultiValue.Model.isMStarDiv_of_constant_values hc hvalue hg

/-- Adaptive form: the actual
coefficient series is normal when the independent classes together
have positive relative mass. No fixed positive-share class is required.
-/
theorem multi_value_series_normal_of_independent_mass
    {r : ℕ} {a : Fin r → ℕ} (d : MultiValueDatum a) {B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hshare : hasIndependentMultiValueMass d B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) :=
  LambertDigits.MultiValue.Model.multiValue_normal_of_independent_mass_positive d hB hg hshare

/-- a single independent active value with positive
mass share suffices; all remaining values may be dependent on the base.
-/
theorem multi_value_series_normal_of_independent_class
    {r : ℕ} {a : Fin r → ℕ} (d : MultiValueDatum a) {B : ℕ} (hB : 2 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (b : Fin r)
    (hind : LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B)
    (hshare : d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) :=
  LambertDigits.MultiValue.Model.multiValue_normal_of_independent_class d hB hg b hind hshare

/-- the exact real-scale near-integer and one-sided
zero-block bounds, and both stated nonnormality consequences, for
several positive exponents of a common integer base.
-/
theorem multi_value_resonant_zero_blocks
    {r c t : ℕ} {a : Fin r → ℕ} (hc : 2 ≤ c) (ht : 1 ≤ t)
    (weight : Fin r → ℕ) (hweight : ∀ b, 0 < weight b)
    (hvalue : ∀ b, a b = c ^ weight b)
    {g : ℕ → ℤ} (hg : isMultiValueMultiplicative a g) :
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, ∀ L : ℕ, Lε ≤ L →
      Real.exp (-(LambertDigits.Resonance.ZeroBlocks.supportDensity g + ε) * (L : ℝ)) ≤
        LambertDigits.Resonance.ZeroBlocks.realLowerFrequency
          (LambertDigits.Resonance.ZeroBlocks.zeroEvent (c ^ t) (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ t) g) L) ∧
      ((∀ n : ℕ, 0 < n → 0 ≤ g n) →
        Real.exp (-(LambertDigits.Resonance.ZeroBlocks.supportDensity g + ε) * (L : ℝ)) ≤
          LambertDigits.Resonance.ZeroBlocks.realLowerFrequency
            (LambertDigits.Resonance.ZeroBlocks.oneSidedEvent (c ^ t) (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ t) g) L))) ∧
    (LambertDigits.Resonance.ZeroBlocks.supportDensity g < Real.log (c ^ t : ℕ) →
      ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ t) g)) ∧
    (3 ≤ c ^ t →
      ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (c ^ t) (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ t) g)) := by
  obtain ⟨d, hd⟩ := hg
  let e := LambertDigits.MultiValue.Model.Resonant.Data.ofMultiValue d weight hc hweight hvalue
  have he : ∀ n : ℕ, 0 < n → g n = e.coeff n := hd
  exact ⟨fun _ hε => LambertDigits.MultiValue.Model.Resonant.theoremZero e hc ht he hε,
    LambertDigits.MultiValue.Model.Resonant.notNormalOfSupport e hc ht he,
    fun hB => LambertDigits.MultiValue.Model.Resonant.notNormalOfBaseThree e hc ht hB he⟩

/-- in every base at least three, with
positive mass for each class, the actual series is normal exactly when
at least one active value is multiplicatively independent of the base.
-/
theorem multi_value_series_normal_iff_independent
    {r B : ℕ} {a : Fin r → ℕ} (d : MultiValueDatum a) (hB : 3 ≤ B)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hshare : ∀ b, d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) ↔
      ∃ b, LambertDigits.Resonance.Geometry.Converse.MultiplicativelyIndependent (a b) B :=
  LambertDigits.MultiValue.Model.multiValue_normal_iff_independent d hB hg hshare

/-- an active value which is not a power
of two implies binary normality if its class has positive mass.
-/
theorem multi_value_binary_normal_of_not_power
    {r : ℕ} {a : Fin r → ℕ} (d : MultiValueDatum a)
    {g : ℕ → ℤ} (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (b : Fin r)
    (hvalue : ¬∃ e : ℕ, a b = 2 ^ e) (hshare : d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Resonance.ZeroBlocks.seriesValue 2 g) :=
  LambertDigits.MultiValue.Model.multiValue_binary_normal_of_not_power d hg b hvalue hshare

/-- common binary powers give nonnormality
under the exact support-density threshold, without a class-share assumption.
-/
theorem multi_value_binary_not_normal_of_support
    {r : ℕ} {a : Fin r → ℕ} (weight : Fin r → ℕ)
    (hweight : ∀ b, 0 < weight b) (hvalue : ∀ b, a b = 2 ^ weight b)
    {g : ℕ → ℤ} (hg : isMultiValueMultiplicative a g)
    (hδ : LambertDigits.Resonance.ZeroBlocks.supportDensity g < Real.log 2) :
    ¬LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal 2 (LambertDigits.Resonance.ZeroBlocks.seriesValue 2 g) := by
  have h := (multi_value_resonant_zero_blocks (c := 2) (t := 1)
    (by decide) (by decide) weight hweight hvalue hg).2.1
  simpa only [pow_one, Nat.cast_ofNat] using h hδ

end LambertDigits
