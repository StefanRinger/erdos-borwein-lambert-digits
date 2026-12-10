import LambertDigits.Collision.CorrelationRegularity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Residue-class counting and integration of the TT exceptional set

For fixed X, the functions stay fixed throughout the integration.
The norm is inside the logarithmic integral. This module contains
no literature input or unproved analytic input.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

open LambertDigits.Collision

/-- A residue class contains at most `u/W+1` integers in `(u,2u]`.
The actual natural sources and integer residue class stay unchanged;
negative residue representatives are allowed. -/
theorem card_residue_class_le {u : ℝ} (hu : 0 < u) {W : ℕ} (hW : 1 ≤ W) (b : ℤ) :
    (((Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
      (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ))).card : ℝ) ≤
        u / (W : ℝ) + 1 := by
  let S := (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
    (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ))
  let j : ℕ → ℤ := fun n => ((n : ℤ) - b) / (W : ℤ)
  let lo : ℝ := (u - (b : ℝ)) / (W : ℝ)
  let hi : ℝ := (2 * u - (b : ℝ)) / (W : ℝ)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hW)
  have hj (n : ℕ) (hn : n ∈ S) : (j n : ℝ) = ((n : ℝ) - (b : ℝ)) / (W : ℝ) := by
    have hm : (n : ℤ) % (W : ℤ) = b % (W : ℤ) := (mem_filter.mp hn).2
    have hd : (W : ℤ) ∣ (n : ℤ) - b := Int.modEq_iff_dvd.mp hm.symm
    have he : j n * (W : ℤ) = (n : ℤ) - b := Int.ediv_mul_cancel hd
    apply (eq_div_iff hW0.ne').mpr
    exact_mod_cast he
  have hmaps : Set.MapsTo j (S : Set ℕ) (Ioc ⌊lo⌋ ⌊hi⌋ : Finset ℤ) := by
    intro n hn
    have hnI := mem_Ioc.mp (mem_filter.mp hn).1
    have hnlo : u < (n : ℝ) := (Nat.floor_lt hu.le).mp hnI.1
    have hnhi : (n : ℝ) ≤ 2 * u := (Nat.le_floor_iff (by positivity)).mp hnI.2
    apply mem_Ioc.mpr
    constructor
    · apply Int.floor_lt.mpr
      rw [hj n hn]
      exact (div_lt_div_iff_of_pos_right hW0).mpr (by linarith)
    · apply Int.le_floor.mpr
      rw [hj n hn]
      exact (div_le_div_iff_of_pos_right hW0).mpr (by linarith)
  have hinj : (S : Set ℕ).InjOn j := by
    intro n hn m hm hnm
    have he : ((n : ℝ) - (b : ℝ)) / (W : ℝ) =
        ((m : ℝ) - (b : ℝ)) / (W : ℝ) := by rw [← hj n hn, ← hj m hm, hnm]
    have hnr : (n : ℝ) = m := by
      have := (div_left_inj' hW0.ne').mp he
      linarith
    exact_mod_cast hnr
  have hc := card_le_card_of_injOn j hmaps hinj
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]
    exact (div_le_div_iff_of_pos_right hW0).mpr (by linarith)
  have hfloor : ⌊lo⌋ ≤ ⌊hi⌋ := Int.floor_mono hlohi
  have ht : ((Ioc ⌊lo⌋ ⌊hi⌋ : Finset ℤ).card : ℝ) = (⌊hi⌋ : ℝ) - (⌊lo⌋ : ℝ) := by
    rw [Int.card_Ioc]
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hfloor))
  have hhi := Int.floor_le hi
  have hlo := Int.lt_floor_add_one lo
  have hdiff : hi - lo = u / (W : ℝ) := by dsimp [hi, lo]; ring
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ ((Ioc ⌊lo⌋ ⌊hi⌋ : Finset ℤ).card : ℝ) := by exact_mod_cast hc
    _ = (⌊hi⌋ : ℝ) - (⌊lo⌋ : ℝ) := ht
    _ ≤ u / (W : ℝ) + 1 := by linarith

/-- The required trivial bound is independent of modulus W except
for the visible boundary term W/u. No multiplicativity is needed. -/
theorem norm_normalized_correlation_le_one_add (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    {W : ℕ} (hW : 1 ≤ W) (b h₁' h₂' : ℤ) {u : ℝ} (hu : 0 < u) :
    ‖normalizedCorrelation g₁ g₂ W b h₁' h₂' u‖ ≤ 1 + (W : ℝ) / u := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hW)
  let S := (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
    (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ))
  have hsum : ‖∑ n ∈ S, integerValuedExtension g₁ ((n : ℤ) + h₁') *
      integerValuedExtension g₂ ((n : ℤ) + h₂')‖ ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ S, ‖integerValuedExtension g₁ ((n : ℤ) + h₁') *
          integerValuedExtension g₂ ((n : ℤ) + h₂')‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, (1 : ℝ) := by
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        exact (mul_le_mul (norm_integer_valued_extension_le_one h₁ _)
          (norm_integer_valued_extension_le_one h₂ _) (norm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      _ = (S.card : ℝ) := by simp
  unfold normalizedCorrelation
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu]
  calc
    _ ≤ (W : ℝ) / u * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg hW0.le hu.le)
    _ ≤ (W : ℝ) / u * (u / (W : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (card_residue_class_le hu hW b) (div_nonneg hW0.le hu.le)
    _ = 1 + (W : ℝ) / u := by field_simp

set_option backward.isDefEq.respectTransparency false in
/-- Simple scale measurability for fixed functions and arbitrary W. -/
theorem measurable_correlation (g₁ g₂ : ℕ → ℂ) (W : ℕ) (b h₁ h₂ : ℤ) :
    Measurable (normalizedCorrelation g₁ g₂ W b h₁ h₂) := by
  let F : ℕ × ℕ → ℂ := fun p =>
    ∑ n ∈ (Ioc p.1 p.2).filter
      (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ)),
      integerValuedExtension g₁ ((n : ℤ) + h₁) *
        integerValuedExtension g₂ ((n : ℤ) + h₂)
  have hF : Measurable F := measurable_of_countable F
  have hpair : Measurable (fun u : ℝ => (⌊u⌋₊, ⌊2 * u⌋₊)) :=
    measurable_id.nat_floor.prodMk ((measurable_const.mul measurable_id).nat_floor)
  have hsum : Measurable (fun u : ℝ => F (⌊u⌋₊, ⌊2 * u⌋₊)) := hF.comp hpair
  change Measurable (fun u : ℝ => ((W : ℂ) / (u : ℂ)) * F (⌊u⌋₊, ⌊2 * u⌋₊))
  exact (measurable_const.div Complex.measurable_ofReal).mul hsum

/-- Local boundedness on a positive compact interval suffices
for logarithmically weighted integrability. -/
theorem weighted_integrableOn {F : ℝ → ℝ} (hF : Measurable F)
    {a b C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hb : ∀ u ∈ Set.Icc a b, |F u| ≤ C) :
    IntegrableOn (fun u => F u / u) (Set.Icc a b) := by
  have hi : Integrable (fun _u : ℝ => C) (volume.restrict (Set.Icc a b)) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine hi.mono' (hF.div measurable_id).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu1 : 1 ≤ u := ha.trans hu.1
  have hu0 : 0 < u := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
  exact (hb u hu).trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hu1)])

/-- Integrability for every positive W; no TT bound is used here. -/
theorem integrable_on_norm_correlation_div (g₁ g₂ : ℕ → ℂ)
    (h₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (h₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    {W : ℕ} (hW : 1 ≤ W) (b h₁' h₂' : ℤ) {X : ℝ} (hX : 1 ≤ X) :
    IntegrableOn (fun u => ‖normalizedCorrelation g₁ g₂ W b h₁' h₂' u‖ / u)
      (Set.Icc (Real.sqrt X) X) := by
  apply weighted_integrableOn (measurable_correlation g₁ g₂ W b h₁' h₂').norm
    (Real.one_le_sqrt.mpr hX) (C := 1 + (W : ℝ)) (by positivity)
  intro u hu
  rw [abs_of_nonneg (norm_nonneg _)]
  have hu1 : 1 ≤ u := (Real.one_le_sqrt.mpr hX).trans hu.1
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  calc
    _ ≤ 1 + (W : ℝ) / u := norm_normalized_correlation_le_one_add g₁ g₂ h₁ h₂ hW b h₁' h₂' hu0
    _ ≤ 1 + (W : ℝ) := add_le_add le_rfl (div_le_self (Nat.cast_nonneg _) hu1)

/-- The exact normalized logarithmic mass of the full scale window. -/
theorem logarithmic_mean_const (c : ℝ) {X : ℝ} (hX : 1 < X) :
    logarithmicMean (fun _ => c) X = c / 2 := by
  have hX0 : 0 < X := lt_trans zero_lt_one hX
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hsX : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX.le)
  have hlog : Real.log X ≠ 0 := (Real.log_pos hX).ne'
  have hi : (∫ u in Set.Icc (Real.sqrt X) X, c / u) = c * (Real.log X / 2) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hsX, integral_inv_of_pos hs hX0,
      Real.log_div hX0.ne' hs.ne', Real.log_sqrt hX0.le]
    ring
  unfold logarithmicMean
  rw [hi]
  field_simp

/-- Only the trivial bound 2 is used on the exceptional set, and
the TT bound on its complement. The norm is taken before integration. -/
theorem exception_set_integral_le {F : ℝ → ℝ} {X C_E C_K ε : ℝ}
    (hX : 1 < X)
    (hF : IntegrableOn (fun u => F u / u) (Set.Icc (Real.sqrt X) X))
    (hCK : 0 ≤ C_K) (hε : 0 ≤ ε) {E : Set ℝ}
    (hE : MeasurableSet E) (hEI : E ⊆ Set.Icc (Real.sqrt X) X)
    (hEmass : (∫ u in E, (1 : ℝ) / u) / Real.log X ≤ C_E * ε)
    (hbound : ∀ u ∈ Set.Icc (Real.sqrt X) X, F u ≤ 2)
    (hoff : ∀ u ∈ Set.Icc (Real.sqrt X) X, u ∉ E → F u ≤ C_K * ε) :
    logarithmicMean F X ≤ (2 * C_E + C_K / 2) * ε := by
  let I := Set.Icc (Real.sqrt X) X
  have hs : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX.le
  have hlog : 0 < Real.log X := Real.log_pos hX
  have htwo : IntegrableOn (fun u : ℝ => (2 : ℝ) / u) I :=
    weighted_integrableOn measurable_const hs (C := 2) (by norm_num) (by intro u hu; norm_num)
  have hconst : IntegrableOn (fun u : ℝ => (C_K * ε) / u) I :=
    weighted_integrableOn measurable_const hs (abs_nonneg (C_K * ε))
      (fun _ _ => le_rfl)
  have hind : IntegrableOn (E.indicator (fun u : ℝ => (2 : ℝ) / u)) I :=
    htwo.indicator hE
  have hmono : (∫ u in I, F u / u) ≤
      ∫ u in I, E.indicator (fun u : ℝ => (2 : ℝ) / u) u + C_K * ε / u := by
    apply setIntegral_mono_on hF (hind.add hconst) measurableSet_Icc
    intro u hu
    simp only [Pi.add_apply]
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one (hs.trans hu.1)
    by_cases huE : u ∈ E
    · rw [Set.indicator_of_mem huE]
      have hpoint : F u ≤ 2 + C_K * ε :=
        (hbound u hu).trans (le_add_of_nonneg_right (mul_nonneg hCK hε))
      simpa only [add_div] using div_le_div_of_nonneg_right hpoint hu0.le
    · rw [Set.indicator_of_notMem huE, zero_add]
      exact div_le_div_of_nonneg_right (hoff u hu huE) hu0.le
  rw [integral_add hind hconst, setIntegral_indicator hE,
    Set.inter_eq_right.mpr hEI] at hmono
  have htwoE : (∫ u in E, (2 : ℝ) / u) = 2 * ∫ u in E, (1 : ℝ) / u := by
    simp_rw [div_eq_mul_inv, one_mul]
    rw [integral_const_mul]
  rw [htwoE] at hmono
  have hn := div_le_div_of_nonneg_right hmono hlog.le
  rw [add_div, mul_div_assoc] at hn
  have hc : (∫ u in I, C_K * ε / u) / Real.log X = C_K * ε / 2 :=
    logarithmic_mean_const (C_K * ε) hX
  rw [hc] at hn
  change logarithmicMean F X ≤ _ at hn
  calc
    _ ≤ 2 * ((∫ u in E, (1 : ℝ) / u) / Real.log X) + C_K * ε / 2 := hn
    _ ≤ 2 * (C_E * ε) + C_K * ε / 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hEmass (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
    _ = (2 * C_E + C_K / 2) * ε := by ring

/-- A directly usable correlation conclusion with an arbitrary residue
class and both integer shifts. -/
theorem correlation_integral_le (g₁ g₂ : ℕ → ℂ)
    (hg₁ : ∀ n : ℕ, ‖g₁ n‖ ≤ 1) (hg₂ : ∀ n : ℕ, ‖g₂ n‖ ≤ 1)
    {W : ℕ} (hW : 1 ≤ W) (b h₁ h₂ : ℤ) {X C_E C_K ε : ℝ}
    (hX : 1 < X) (hWX : (W : ℝ) ≤ Real.sqrt X)
    (hCK : 0 ≤ C_K) (hε : 0 ≤ ε) {E : Set ℝ}
    (hE : MeasurableSet E) (hEI : E ⊆ Set.Icc (Real.sqrt X) X)
    (hEmass : (∫ u in E, (1 : ℝ) / u) / Real.log X ≤ C_E * ε)
    (hoff : ∀ u ∈ Set.Icc (Real.sqrt X) X, u ∉ E →
      ‖normalizedCorrelation g₁ g₂ W b h₁ h₂ u‖ ≤ C_K * ε) :
    logarithmicMean (fun u => ‖normalizedCorrelation g₁ g₂ W b h₁ h₂ u‖) X ≤
      (2 * C_E + C_K / 2) * ε := by
  apply exception_set_integral_le hX
    (integrable_on_norm_correlation_div g₁ g₂ hg₁ hg₂ hW b h₁ h₂ hX.le)
    hCK hε hE hEI hEmass ?_ hoff
  intro u hu
  have hu0 : 0 < u := (Real.sqrt_pos.mpr (lt_trans zero_lt_one hX)).trans_le hu.1
  have hw : (W : ℝ) / u ≤ 1 := (div_le_one hu0).mpr (hWX.trans hu.1)
  have hn := norm_normalized_correlation_le_one_add g₁ g₂ hg₁ hg₂ hW b h₁ h₂ hu0
  linarith

#print axioms card_residue_class_le
#print axioms norm_normalized_correlation_le_one_add
#print axioms exception_set_integral_le
#print axioms correlation_integral_le

end LambertDigits.PrimeInputs
