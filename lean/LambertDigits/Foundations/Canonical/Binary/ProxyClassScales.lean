import LambertDigits.Foundations.Canonical.Binary.ProxyClasses
import LambertDigits.Binary.ProxyPairDistance
import LambertDigits.Foundations.Canonical.Collision.IntegratedDeviation

/-!
# Actual class counts and their local logarithmic integrability

These are literal finite source-pair counts. The periodic representative
is used only in the model calculation; on actual positive sources the
predicate is the original valuation configuration and source phase.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyClassScales
open LambertDigits.Collision FiniteEncoding ProxyClasses ProxyFourier ProxyPairDistance

def sourceClass (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (n : ℕ) : Prop :=
  finiteValuationConfig sites S₀ k n = x ∧ n % t = ξ.val

theorem pairHolds_iff_sourceClass {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (q n : ℕ) :
    pairHolds tags (configurationUnit tags tags.bound x)
      (configurationUnit tags tags.bound x) t ξ.val (t * q) n ↔
      sourceClass sites S₀ k t x ξ n ∧ sourceClass sites S₀ k t x ξ (n + t * q) := by
  have hcode (m : ℕ) : (valuationCode tags m : ZMod (c ^ tags.bound)) =
      configurationUnit tags tags.bound x ↔ finiteValuationConfig sites S₀ k m = x := by
    have hh := codeClassIndicator_eq_configuration tags hc x m
    by_cases h₁ : (valuationCode tags m : ZMod (c ^ tags.bound)) =
        configurationUnit tags tags.bound x <;>
      by_cases h₂ : finiteValuationConfig sites S₀ k m = x <;>
      simp_all [codeClassIndicator]
  have hmod : ((n : ℤ) % t = (ξ.val : ℤ) % t) ↔ n % t = ξ.val := by
    rw [← Int.natCast_mod, ← Int.natCast_mod, Int.natCast_inj,
      Nat.mod_eq_of_lt ξ.isLt]
  simp only [pairHolds, hmod, hcode, sourceClass,
    Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
  tauto

theorem fullSum_eq_shortClassMean {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (X u : ℝ) :
    fullSum tags (configurationUnit tags tags.bound x)
      (configurationUnit tags tags.bound x) t ξ.val u (Icc 1 (H X / t))
      (fun q => t * q) =
      (shortClassMean t (sourceClass sites S₀ k t x ξ) X u : ℂ) := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  unfold fullSum shortClassMean
  simp_rw [binary_pairSources_fourier tags _ _ _ _ ht,
    pairHolds_iff_sourceClass tags hc, and_assoc]
  simp only [← sum_div, shortClassSources, Nat.cast_sum,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]

def collisionExcess (t : ℕ) (P : ℕ → Prop) (v u : ℝ) : ℝ :=
  max 0 (classCollisionMean t P u - v)

theorem measurable_classCollisionMean (t : ℕ) (P : ℕ → Prop) :
    Measurable (classCollisionMean t P) := by
  let f : ℕ × ℕ → ℝ := fun p => ((classPairs t P (Ioc p.1 p.2)).card : ℝ)
  have hfloor : Measurable (fun u : ℝ => (⌊u⌋₊, ⌊2 * u⌋₊)) := by fun_prop
  have hm := (measurable_of_countable f).comp hfloor
  change Measurable (fun u : ℝ => f (⌊u⌋₊, ⌊2 * u⌋₊) / u)
  exact hm.div measurable_id

theorem classCollisionMean_nonneg (t : ℕ) (P : ℕ → Prop) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ classCollisionMean t P u := by
  unfold classCollisionMean
  positivity

theorem classCollisionMean_le_four_mul (t : ℕ) (P : ℕ → Prop)
    {u : ℝ} (hu : 0 < u) : classCollisionMean t P u ≤ 4 * u := by
  have hc : (classPairs t P (LambertDigits.Arithmetic.Model.sample u)).card ≤ ⌊2 * u⌋₊ * ⌊2 * u⌋₊ := by
    calc
      _ ≤ ((LambertDigits.Arithmetic.Model.sample u) ×ˢ (LambertDigits.Arithmetic.Model.sample u)).card := card_filter_le _ _
      _ = (⌊2 * u⌋₊ - ⌊u⌋₊) * (⌊2 * u⌋₊ - ⌊u⌋₊) := by
        rw [card_product, LambertDigits.Arithmetic.Model.sample, Nat.card_Ioc]
      _ ≤ ⌊2 * u⌋₊ * ⌊2 * u⌋₊ :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hcast : ((classPairs t P (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) ≤
      (⌊2 * u⌋₊ : ℝ) * ⌊2 * u⌋₊ := by exact_mod_cast hc
  have hf : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hsq := mul_le_mul hf hf (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * u)
  unfold classCollisionMean
  apply (div_le_iff₀ hu).mpr
  nlinarith

theorem collisionExcess_nonneg (t : ℕ) (P : ℕ → Prop) (v u : ℝ) :
    0 ≤ collisionExcess t P v u := le_max_left _ _

theorem measurable_collisionExcess (t : ℕ) (P : ℕ → Prop) (v : ℝ) :
    Measurable (collisionExcess t P v) :=
  measurable_const.max ((measurable_classCollisionMean t P).sub measurable_const)

theorem collisionExcess_local_bound (t : ℕ) (P : ℕ → Prop) (v : ℝ)
    {a b u : ℝ} (ha : 1 ≤ a) (hu : u ∈ Set.Icc a b) :
    |collisionExcess t P v u| ≤ 4 * max b 0 + |v| := by
  have hu0 : 0 < u := by linarith [hu.1]
  rw [abs_of_nonneg (collisionExcess_nonneg _ _ _ _)]
  apply max_le (by positivity)
  have hb := classCollisionMean_le_four_mul t P hu0
  have hv := neg_le_abs v
  have hu' := hu.2.trans (le_max_left b 0)
  linarith

theorem collisionExcess_integrable (t : ℕ) (P : ℕ → Prop) (v : ℝ)
    {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => collisionExcess t P v u / u) (Set.Icc a b) :=
  weighted_integrable_on_of_local_bound (measurable_collisionExcess t P v) ha
    (by positivity : 0 ≤ 4 * max b 0 + |v|)
    (fun _ => collisionExcess_local_bound t P v ha)

#print axioms fullSum_eq_shortClassMean
#print axioms classCollisionMean_le_four_mul
#print axioms collisionExcess_integrable

end LambertDigits.Binary.ProxyClassScales
