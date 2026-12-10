import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SievePatternCRT
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The actual selected-prime Euler product versus the independent core mass -/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem log_one_sub_quadratic_bounds {x : ℝ} (_hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    -x - 2 * x^2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hp : 0 < 1 - x := by linarith
  have hinv : (1 - x)⁻¹ ≤ 1 + x + 2 * x^2 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    have hh : 0 ≤ x^2 * (1 - 2 * x) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  constructor
  · linarith [Real.one_sub_inv_le_log_of_pos hp]
  · linarith [Real.log_le_sub_one_of_pos hp]

theorem unselected_log_euler_error {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x)
    (hrx : r * x ≤ 1 / 2) :
    |Real.log (1 - r * x) - r * Real.log (1 - x)| ≤ 2 * r^2 * x^2 := by
  have hr0 : 0 ≤ r := by linarith
  have hxhalf : x ≤ 1 / 2 := by nlinarith
  have h₁ := log_one_sub_quadratic_bounds hx hxhalf
  have h₂ := log_one_sub_quadratic_bounds (mul_nonneg hr0 hx) hrx
  have hlo := mul_le_mul_of_nonneg_left h₁.1 hr0
  have hup := mul_le_mul_of_nonneg_left h₁.2 hr0
  have hscale : 2 * r * x^2 ≤ 2 * r^2 * x^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith : 2 * r ≤ 2 * r^2) (sq_nonneg x)
  apply abs_le.mpr
  constructor <;> nlinarith

theorem selected_log_euler_error {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x)
    (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) - r * Real.log (1 - x)| ≤ 2 * r * x := by
  have hh := log_one_sub_quadratic_bounds hx hxhalf
  have hlog : 0 ≤ -Real.log (1 - x) := by linarith
  have hlogup : -Real.log (1 - x) ≤ 2 * x := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hlogup (show 0 ≤ r - 1 by linarith)
  have hnonneg : 0 ≤ (r - 1) * (-Real.log (1 - x)) := mul_nonneg (by linarith) hlog
  have he : Real.log (1 - x) - r * Real.log (1 - x) =
      (r - 1) * (-Real.log (1 - x)) := by ring
  rw [he, abs_of_nonneg hnonneg]
  nlinarith

theorem abs_exp_sub_one_le {x E : ℝ} (h : |x| ≤ E) :
    |Real.exp x - 1| ≤ Real.exp E - 1 := by
  have hh := abs_le.mp h
  have hup := Real.exp_le_exp.mpr hh.2
  have hlo := Real.add_one_le_exp x
  have hE := Real.add_one_le_exp E
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace PrimePatternGeometry

variable (G : PrimePatternGeometry)

noncomputable def sieveEulerProduct : ℝ :=
  ∏ p ∈ G.primes, (1 - (G.localMultiplicity p : ℝ) / p)

noncomputable def independentEulerProduct : ℝ :=
  (∏ p ∈ G.primes, (1 - (p : ℝ)⁻¹)) ^ G.shifts.card

noncomputable def eulerLogError : ℝ :=
  2 * (G.shifts.card : ℝ)^2 * (∑ p ∈ G.primes, (p : ℝ)⁻¹^2) +
    2 * (G.shifts.card : ℝ) * (∑ p ∈ G.selected, (p : ℝ)⁻¹)

theorem localMultiplicity_le_card (hr : 1 ≤ G.shifts.card) (p : ℕ) :
    G.localMultiplicity p ≤ G.shifts.card := by
  unfold localMultiplicity
  split_ifs <;> omega

theorem local_ratio_le_half (hr : 1 ≤ G.shifts.card)
    (hlarge : ∀ p ∈ G.primes, 2 * G.shifts.card ≤ p) {p : ℕ} (hp : p ∈ G.primes) :
    (G.localMultiplicity p : ℝ) / p ≤ 1 / 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (G.prime p hp).pos
  have hpc : 2 * (G.shifts.card : ℝ) ≤ p := by exact_mod_cast hlarge p hp
  have hρ : (G.localMultiplicity p : ℝ) ≤ G.shifts.card := by
    exact_mod_cast G.localMultiplicity_le_card hr p
  apply (div_le_iff₀ hp0).mpr
  linarith

theorem sieveEulerProduct_pos (hr : 1 ≤ G.shifts.card)
    (hlarge : ∀ p ∈ G.primes, 2 * G.shifts.card ≤ p) : 0 < G.sieveEulerProduct := by
  apply prod_pos
  intro p hp
  have hh := G.local_ratio_le_half hr hlarge hp
  linarith

theorem independentEulerProduct_pos : 0 < G.independentEulerProduct := by
  apply pow_pos
  apply prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (G.prime p hp).one_lt
  have hi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  linarith

theorem eulerLogError_nonneg : 0 ≤ G.eulerLogError := by
  unfold eulerLogError
  positivity

theorem log_euler_difference_le (hr : 1 ≤ G.shifts.card)
    (hlarge : ∀ p ∈ G.primes, 2 * G.shifts.card ≤ p) :
    |Real.log G.sieveEulerProduct - Real.log G.independentEulerProduct| ≤ G.eulerLogError := by
  have hlocal (p : ℕ) (hp : p ∈ G.primes) :
      |Real.log (1 - (G.localMultiplicity p : ℝ) / p) -
        (G.shifts.card : ℝ) * Real.log (1 - (p : ℝ)⁻¹)| ≤
      2 * (G.shifts.card : ℝ)^2 * (p : ℝ)⁻¹^2 +
        (if p ∈ G.selected then 2 * (G.shifts.card : ℝ) * (p : ℝ)⁻¹ else 0) := by
    have hr' : (1 : ℝ) ≤ G.shifts.card := by exact_mod_cast hr
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (G.prime p hp).two_le
    have hq : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    have hqhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp2
    by_cases hd : p ∈ G.selected
    · simp only [localMultiplicity, if_pos hd, Nat.cast_one, one_div]
      exact (selected_log_euler_error hr' hq hqhalf).trans
        (le_add_of_nonneg_left (by positivity))
    · simp only [localMultiplicity, if_neg hd, add_zero, div_eq_mul_inv]
      apply unselected_log_euler_error hr' hq
      have hh : (G.shifts.card : ℝ) / p ≤ 1 / 2 := by
        apply (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr
        have hpbig : 2 * (G.shifts.card : ℝ) ≤ p := by exact_mod_cast hlarge p hp
        linarith
      simpa only [div_eq_mul_inv] using hh
  have hE : Real.log G.sieveEulerProduct =
      ∑ p ∈ G.primes, Real.log (1 - (G.localMultiplicity p : ℝ) / p) := by
    apply Real.log_prod
    intro p hp
    have hh := G.local_ratio_le_half hr hlarge hp
    linarith
  have hV : Real.log G.independentEulerProduct =
      ∑ p ∈ G.primes, (G.shifts.card : ℝ) * Real.log (1 - (p : ℝ)⁻¹) := by
    unfold independentEulerProduct
    rw [Real.log_pow, Real.log_prod, mul_sum]
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (G.prime p hp).one_lt
    have hi := inv_lt_one_of_one_lt₀ hp1
    linarith
  rw [hE, hV, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ G.primes, |Real.log (1 - (G.localMultiplicity p : ℝ) / p) -
        (G.shifts.card : ℝ) * Real.log (1 - (p : ℝ)⁻¹)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ G.primes, (2 * (G.shifts.card : ℝ)^2 * (p : ℝ)⁻¹^2 +
        (if p ∈ G.selected then 2 * (G.shifts.card : ℝ) * (p : ℝ)⁻¹ else 0)) :=
      sum_le_sum hlocal
    _ = G.eulerLogError := by
      unfold eulerLogError
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      have he : G.primes.filter (fun p => p ∈ G.selected) = G.selected := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨G.selected_subset h, h⟩⟩
      rw [he, ← mul_sum]

theorem sieveEulerProduct_relative_error (hr : 1 ≤ G.shifts.card)
    (hlarge : ∀ p ∈ G.primes, 2 * G.shifts.card ≤ p) :
    |G.sieveEulerProduct - G.independentEulerProduct| ≤
      (Real.exp G.eulerLogError - 1) * G.independentEulerProduct := by
  have hE := G.sieveEulerProduct_pos hr hlarge
  have hV := G.independentEulerProduct_pos
  have he : Real.exp (Real.log G.sieveEulerProduct - Real.log G.independentEulerProduct) =
      G.sieveEulerProduct / G.independentEulerProduct := by
    rw [Real.exp_sub, Real.exp_log hE, Real.exp_log hV]
  have hh := abs_exp_sub_one_le (G.log_euler_difference_le hr hlarge)
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_right hh hV.le
  have hid : |G.sieveEulerProduct / G.independentEulerProduct - 1| * G.independentEulerProduct =
      |G.sieveEulerProduct - G.independentEulerProduct| := by
    calc
      _ = |G.sieveEulerProduct / G.independentEulerProduct - 1| * |G.independentEulerProduct| := by
        rw [abs_of_pos hV]
      _ = |(G.sieveEulerProduct / G.independentEulerProduct - 1) * G.independentEulerProduct| :=
        (abs_mul _ _).symm
      _ = _ := by congr 1; field_simp
  rwa [hid] at hm

end PrimePatternGeometry
end LambertDigits.Digits.Foundation.Resonant
