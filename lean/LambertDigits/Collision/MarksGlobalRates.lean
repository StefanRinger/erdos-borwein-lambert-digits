import LambertDigits.Collision.MarksGlobal
import LambertDigits.Collision.GlobalRates

/-!
# Uniform cost of the common marked exception

The Ω moment majorant is
the same as in the unmarked case. The union of large square divisor
events adds a proportion at most `3*(H+1)/P`. This additional error
vanishes even after multiplication by H/L₀.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

def tauGlobalException (X u : ℝ) : ℝ :=
  ((tauGlobalBad X u (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) / u

def tauGlobalBeta (X : ℝ) : ℝ :=
  globalBeta X + 3 * (H X + 1 : ℕ) / P X

theorem tau_global_exception_nonneg (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ tauGlobalException X u := by
  unfold tauGlobalException
  positivity

theorem tauGlobalBeta_nonneg (X : ℝ) : 0 ≤ tauGlobalBeta X := by
  unfold tauGlobalBeta
  exact add_nonneg (globalBeta_nonneg X) (by positivity)

theorem tau_global_exception_moment_le {X u : ℝ} (hP : 1 ≤ P X)
    (hu : 1 ≤ u) (hH : (H X : ℝ) ≤ u) {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    tauGlobalException X u ≤
      3 * (H X + 1 : ℕ) * z ^ (-(w X : ℝ)) *
        exp ((z - 1) * outsidePrimeSum X u + momentError z) +
          3 * (H X + 1 : ℕ) / P X := by
  have hu0 : 0 < u := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hs : ∀ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, ∀ b ∈ range (H X + 1),
      1 ≤ n + b ∧ n + b ≤ ⌊3 * u⌋₊ := by
    intro n hn b hb
    have hnn := mem_Ioc.mp hn
    have hbb : b ≤ H X := by have hh := mem_range.mp hb; omega
    refine ⟨by omega, ?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr
    have hnu : (n : ℝ) ≤ 2 * u :=
      (by exact_mod_cast hnn.2 : (n : ℝ) ≤ ⌊2 * u⌋₊).trans (Nat.floor_le (by positivity))
    have hbu : (b : ℝ) ≤ u := (by exact_mod_cast hbb : (b : ℝ) ≤ H X).trans hH
    push_cast
    linarith
  have hh := tau_global_bad_card_le (X := X) (u := u) hP
    (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) ⌊3 * u⌋₊ hs hz1 hz2
  have hfloor : (⌊3 * u⌋₊ : ℝ) ≤ 3 * u := Nat.floor_le (by positivity)
  calc
    tauGlobalException X u ≤
        ((H X + 1 : ℕ) * (z ^ (-(w X : ℝ)) * (⌊3 * u⌋₊ : ℝ) *
          exp ((z - 1) * outsidePrimeSum X u + momentError z) + (⌊3 * u⌋₊ : ℝ) / P X)) / u :=
      div_le_div_of_nonneg_right hh hu0.le
    _ ≤ ((H X + 1 : ℕ) * (z ^ (-(w X : ℝ)) * (3 * u) *
          exp ((z - 1) * outsidePrimeSum X u + momentError z) + (3 * u) / P X)) / u := by
      gcongr
    _ = _ := by field_simp

theorem tau_global_exception_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      tauGlobalException X u ≤ tauGlobalBeta X := by
  filter_upwards [outside_prime_sum_uniform, eventually_H_le_sqrt,
    tendsto_sqrt_atTop.eventually_ge_atTop 1, lambda_tendsto.eventually_ge_atTop 1]
    with X hsum hH hsqrt hlam
  intro u hu
  have hP : 1 ≤ P X := by
    exact_mod_cast ((one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (12 : ℕ)).trans (Nat.le_ceil _))
  refine (tau_global_exception_moment_le hP (hsqrt.trans hu) (hH.trans hu)
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)).trans ?_
  unfold tauGlobalBeta globalBeta
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hh := hsum u hu
  nlinarith

theorem H_mul_squareBeta_div_L₀_tendsto :
    Tendsto (fun X => (H X : ℝ) * (3 * (H X + 1 : ℕ) / P X) / L₀ X)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun X => 18 / (lambda X ^ (8 : ℕ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (8 : ℕ) ≠ 0)).comp lambda_tendsto)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hlam
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (rpow_nonneg hlam _)
  · filter_upwards [eventually_H_le_two_sq, lambda_tendsto.eventually_ge_atTop 1]
      with X hH hlam
    have hlam0 : 0 < lambda X := lt_of_lt_of_le zero_lt_one hlam
    have hP : lambda X ^ (12 : ℕ) ≤ (P X : ℝ) := Nat.le_ceil _
    have hP0 : 0 < (P X : ℝ) := (pow_pos hlam0 _).trans_le hP
    have hlam2 : (1 : ℝ) ≤ lambda X ^ (2 : ℕ) := one_le_pow₀ hlam
    have hH1 : ((H X + 1 : ℕ) : ℝ) ≤ 3 * lambda X ^ (2 : ℕ) := by
      push_cast
      linarith
    have hL : 1 ≤ L₀ X := one_le_rpow hlam (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hcoef : (H X : ℝ) * (3 * (H X + 1 : ℕ)) ≤ 18 * lambda X ^ (4 : ℕ) := by
      calc
        _ ≤ (2 * lambda X ^ (2 : ℕ)) * (3 * (3 * lambda X ^ (2 : ℕ))) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (H X : ℝ) * (3 * (H X + 1 : ℕ) / P X) :=
        div_le_self (by positivity) hL
      _ = ((H X : ℝ) * (3 * (H X + 1 : ℕ))) / P X := by ring
      _ ≤ (18 * lambda X ^ (4 : ℕ)) / P X :=
        div_le_div_of_nonneg_right hcoef hP0.le
      _ ≤ (18 * lambda X ^ (4 : ℕ)) / (lambda X ^ (12 : ℕ)) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlam0 _) hP
      _ = 18 / (lambda X ^ (8 : ℕ)) := by field_simp

theorem H_mul_tauGlobalBeta_div_L₀_tendsto :
    Tendsto (fun X => (H X : ℝ) * tauGlobalBeta X / L₀ X) atTop (𝓝 0) := by
  have hh := H_mul_globalBeta_div_L₀_tendsto.add H_mul_squareBeta_div_L₀_tendsto
  simpa only [tauGlobalBeta, mul_add, add_div, add_zero] using hh

theorem tau_global_exception_kernel_cost_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      (H X : ℝ) * tauGlobalException X u / L₀ X ≤ ε := by
  filter_upwards [tau_global_exception_uniform,
    H_mul_tauGlobalBeta_div_L₀_tendsto.eventually (ge_mem_nhds hε),
    lambda_tendsto.eventually_ge_atTop 0] with X hbad hlimit hlam
  intro u hu
  refine le_trans ?_ hlimit
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hbad u hu) (Nat.cast_nonneg _)) (rpow_nonneg hlam _)

#print axioms tau_global_exception_uniform
#print axioms H_mul_tauGlobalBeta_div_L₀_tendsto
#print axioms tau_global_exception_kernel_cost_uniform

end LambertDigits.Collision
