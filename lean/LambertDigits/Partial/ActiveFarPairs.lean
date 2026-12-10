

import LambertDigits.Partial.ActivePairCounts
import LambertDigits.Foundations.Canonical.Binary.ProxyScaleTransfer
import LambertDigits.Foundations.Canonical.Collision.IntegratedDeviation

/-!
# A common distant-pair rate and the actual class excess

The analytic distant-pair rate remains the existing `farError t`.
Only its finite input estimate is replaced by the partially active
pair counter. Measurability and local integrability concern the
actual finite source pairs.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision MeasureTheory
open LambertDigits.Binary.ProxyDistantPairs
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def activeFarMean (X u : ℝ) : ℝ :=
  ((d.activeFarPairs (LambertDigits.Arithmetic.Model.sample u) (H X)).card : ℝ) / u

theorem active_far_mean_le {X u : ℝ} (hu : 1 ≤ u) (huX : u ≤ X) :
    d.activeFarMean X u ≤ farError t X := by
  have hu0 : 0 < u := by linarith
  let S : Finset ℕ := LambertDigits.Arithmetic.Model.sample u
  let N : ℕ := ⌊2 * u⌋₊
  have hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact ⟨by omega, hh.2⟩
  have hN : 1 ≤ N := by
    have hh := Nat.floor_mono (show (1 : ℝ) ≤ 2 * u by linarith)
    simpa only [Nat.floor_one] using hh
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNle : (N : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (2 * X) :=
    (Real.natLog_le_logb N 2).trans
      (Real.logb_le_logb_of_le (by norm_num) hNpos (by linarith))
  have hlog0 : 0 ≤ Real.logb 2 (2 * X) := Real.logb_nonneg (by norm_num) (by linarith)
  have hpsum : (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) ≤ primeReciprocal (3 * X) := by
    change primeReciprocal (2 * u) ≤ primeReciprocal (3 * X)
    exact prime_reciprocal_mono_far (by linarith)
  have hexp : Real.exp (((3 / 2 : ℝ) - 1) *
      ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError (3 / 2)) ≤
      Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz0 : 0 ≤ (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hfirst := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hfirst hz0) hNle
    (Nat.cast_nonneg N) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0) hz0)
  have hnum := mul_le_mul hmul hexp (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog0) hz0)
      (by positivity : 0 ≤ 2 * u))
  have hpairs := d.active_far_pairs_moment_le S N (H X) hS
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  calc
    d.activeFarMean X u ≤
        ((t : ℝ) * (Nat.log 2 N : ℝ) * (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) *
          (N : ℝ) * Real.exp (((3 / 2 : ℝ) - 1) *
            ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hpairs hu0.le
    _ ≤ ((t : ℝ) * Real.logb 2 (2 * X) * (3 / 2 : ℝ) ^ (-((H X / t : ℕ) : ℝ)) *
          (2 * u) * Real.exp ((1 / 2 : ℝ) * primeReciprocal (3 * X) + momentError (3 / 2))) / u :=
      div_le_div_of_nonneg_right hnum hu0.le
    _ = farError t X := by unfold farError; field_simp

theorem active_far_mean_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X, d.activeFarMean X u ≤ ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (farError_tendsto d.one_le_t).eventually (ge_mem_nhds hε)] with X hX hb
  intro u hu
  exact (d.active_far_mean_le ((Real.one_le_sqrt.mpr hX).trans hu.1) hu.2).trans hb

def activeClassesCollisionMean (P : ℕ → Prop) (u : ℝ) : ℝ :=
  ((d.activeClassesPairs P (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u

def activeShortMean (P : ℕ → Prop) (X u : ℝ) : ℝ :=
  (∑ q ∈ Icc 1 (H X / t), ((d.activeShortSources P (LambertDigits.Arithmetic.Model.sample u) q).card : ℝ)) / u

theorem active_classes_collision_mean_short_far (P : ℕ → Prop) (X : ℝ)
    {u : ℝ} (hu : 0 < u) :
    d.activeClassesCollisionMean P u ≤
      d.activeShortMean P X u + d.activeFarMean X u := by
  have hh : ((d.activeClassesPairs P (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) ≤
      (∑ q ∈ Icc 1 (H X / t),
        ((d.activeShortSources P (LambertDigits.Arithmetic.Model.sample u) q).card : ℝ)) +
          ((d.activeFarPairs (LambertDigits.Arithmetic.Model.sample u) (H X)).card : ℝ) := by
    exact_mod_cast d.active_classes_pairs_short_far P (LambertDigits.Arithmetic.Model.sample u) (H X)
  simpa only [activeClassesCollisionMean, activeShortMean, activeFarMean,
    add_div] using div_le_div_of_nonneg_right hh hu.le

def activeClassesExcess (P : ℕ → Prop) (v u : ℝ) : ℝ :=
  max 0 (d.activeClassesCollisionMean P u - v)

theorem active_classes_excess_nonneg (P : ℕ → Prop) (v u : ℝ) :
    0 ≤ d.activeClassesExcess P v u := le_max_left _ _

theorem active_classes_collision_mean_measurable (P : ℕ → Prop) :
    Measurable (d.activeClassesCollisionMean P) := by
  let f : ℕ × ℕ → ℝ := fun p => ((d.activeClassesPairs P (Ioc p.1 p.2)).card : ℝ)
  have hfloor : Measurable (fun u : ℝ => (⌊u⌋₊, ⌊2 * u⌋₊)) := by fun_prop
  have hm := (measurable_of_countable f).comp hfloor
  change Measurable (fun u : ℝ => f (⌊u⌋₊, ⌊2 * u⌋₊) / u)
  exact hm.div measurable_id

theorem active_classes_excess_measurable (P : ℕ → Prop) (v : ℝ) :
    Measurable (d.activeClassesExcess P v) :=
  measurable_const.max ((d.active_classes_collision_mean_measurable P).sub measurable_const)

theorem active_classes_collision_mean_le (P : ℕ → Prop) {u : ℝ} (hu : 0 < u) :
    d.activeClassesCollisionMean P u ≤ 4 * u := by
  have hc : (d.activeClassesPairs P (LambertDigits.Arithmetic.Model.sample u)).card ≤ ⌊2 * u⌋₊ * ⌊2 * u⌋₊ := by
    calc
      _ ≤ ((LambertDigits.Arithmetic.Model.sample u) ×ˢ (LambertDigits.Arithmetic.Model.sample u)).card := card_filter_le _ _
      _ = (⌊2 * u⌋₊ - ⌊u⌋₊) * (⌊2 * u⌋₊ - ⌊u⌋₊) := by
        rw [card_product, LambertDigits.Arithmetic.Model.sample, Nat.card_Ioc]
      _ ≤ ⌊2 * u⌋₊ * ⌊2 * u⌋₊ :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hcast : ((d.activeClassesPairs P (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) ≤
      (⌊2 * u⌋₊ : ℝ) * ⌊2 * u⌋₊ := by exact_mod_cast hc
  have hf : (⌊2 * u⌋₊ : ℝ) ≤ 2 * u := Nat.floor_le (by positivity)
  have hsq := mul_le_mul hf hf (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * u)
  unfold activeClassesCollisionMean
  apply (div_le_iff₀ hu).mpr
  nlinarith

theorem active_classes_excess_integrable (P : ℕ → Prop) (v : ℝ)
    {a b : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun u => d.activeClassesExcess P v u / u) (Set.Icc a b) := by
  apply weighted_integrable_on_of_local_bound (d.active_classes_excess_measurable P v)
    ha (by positivity : 0 ≤ 4 * max b 0 + |v|)
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  rw [abs_of_nonneg (d.active_classes_excess_nonneg P v u)]
  apply max_le (by positivity)
  have hb := d.active_classes_collision_mean_le P hu0
  have hv := neg_le_abs v
  have hu' := hu.2.trans (le_max_left b 0)
  linarith

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_far_mean_uniform
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_classes_excess_integrable
