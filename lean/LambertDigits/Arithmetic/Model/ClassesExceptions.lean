import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.ExceptionRates
import LambertDigits.Arithmetic.Model.PrimeDecomposition
import LambertDigits.Arithmetic.Model.ParameterBounds
import LambertDigits.Arithmetic.Model.ModulusBounds

/-!
# Actual exceptional-class and rest-cap masses

The initial weights remain uniform on every original residue class.  The
rest event counts only primes above the upper edge of the middle window.
The finite bounds are attached to the literal `goodClass`, `probe`, and
`totalWeight` used in the final arithmetic comparison.
-/

noncomputable section
open Filter Finset Real
open scoped Topology BigOperators Classical

namespace LambertDigits.Arithmetic.Model.PaperArray

open PaperParameter

set_option backward.isDefEq.respectTransparency false

def badClassMass (Y : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    if ¬goodClass Y s then (1 : ℝ) else 0

def restCapMass (Y : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n *
    if ∃ t ∈ candidates Y, w Y <
      ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card
    then (1 : ℝ) else 0

theorem badClassMass_nonneg (Y : ℝ) : 0 ≤ badClassMass Y := by
  apply sum_nonneg
  intro s hs
  exact mul_nonneg (initial_weight_nonneg Y s) (by split_ifs <;> norm_num)

theorem restCapMass_nonneg (Y : ℝ) : 0 ≤ restCapMass Y := by
  apply sum_nonneg
  intro n hn
  rw [total_weight_eq_point_mass]
  exact mul_nonneg (point_mass_nonneg _ _ _) (by split_ifs <;> norm_num)

theorem initial_weight_residue_average (Y : ℝ) (f : ℕ → ℝ) :
    (∑ s : Fin (Q Y), initialWeight Y s * f s.val) = residueAverage (Q Y) f := by
  simp only [initialWeight, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range f]
  unfold residueAverage
  ring

theorem badClassMass_le_saturation_add_cap (Y : ℝ) :
    badClassMass Y ≤
      residueAverage (Q Y) (fun s => if ∃ t ∈ candidates Y, ∃ p ∈ (P Y).primesLE,
        p ^ exponentQ Y p ∣ s + t then (1 : ℝ) else 0) +
      residueAverage (Q Y) (fun s => if ∃ t ∈ candidates Y,
        (w Y : ℝ) < (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s + t)) : ℝ)
        then (1 : ℝ) else 0) := by
  have hOmega (s t : ℕ) : ArithmeticFunction.cardFactors (Nat.gcd (Q Y) (s + t)) =
      OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s + t)) := by
    rw [← OmegaIn_univ_eq_cardFactors]
    exact OmegaIn_univ_gcd_eq_bounded (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ)
  have hsite (s : Fin (Q Y)) :
      (if ¬goodClass Y s then (1 : ℝ) else 0) ≤
        (if ∃ t ∈ candidates Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s.val + t then (1 : ℝ) else 0) +
        (if ∃ t ∈ candidates Y, (w Y : ℝ) <
          (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ)
          then (1 : ℝ) else 0) := by
    by_cases hs : ∃ t ∈ candidates Y, ∃ p ∈ (P Y).primesLE,
        p ^ exponentQ Y p ∣ s.val + t
    · rw [if_pos hs]
      split_ifs <;> norm_num
    by_cases hc : ∃ t ∈ candidates Y, (w Y : ℝ) <
        (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ)
    · rw [if_pos hc]
      split_ifs <;> norm_num
    have hg : goodClass Y s := by
      constructor
      · intro t ht p hp hdiv
        exact hs ⟨t, ht, p, hp, hdiv⟩
      · intro t ht
        have hnot : ¬(w Y : ℝ) <
            (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ) :=
          fun h => hc ⟨t, ht, h⟩
        have hn : OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) ≤ w Y := by
          exact_mod_cast (le_of_not_gt hnot)
        simpa only [smallPartial, hOmega] using hn
    simp only [hg, not_true_eq_false, if_false, hs, hc, add_zero, le_refl]
  unfold badClassMass
  calc
    _ ≤ ∑ s : Fin (Q Y), initialWeight Y s *
        ((if ∃ t ∈ candidates Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s.val + t then (1 : ℝ) else 0) +
        (if ∃ t ∈ candidates Y, (w Y : ℝ) <
          (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ)
          then (1 : ℝ) else 0)) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsite s) (initial_weight_nonneg Y s)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [initial_weight_residue_average Y
        (fun s => if ∃ t ∈ candidates Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s + t then (1 : ℝ) else 0),
        initial_weight_residue_average Y
        (fun s => if ∃ t ∈ candidates Y, (w Y : ℝ) <
          (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s + t)) : ℝ)
          then (1 : ℝ) else 0)]

/-- Both initial exclusions, on the unchanged original class space. -/
theorem badClassMass_finite_bound (Y : ℝ) (hlambda : 0 < lambda Y)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    badClassMass Y ≤
      ((candidates Y).card : ℝ) * P Y * (lambda Y) ^ (-30 : ℝ) +
      ((candidates Y).card : ℝ) * z ^ (-(w Y : ℝ)) *
        exp ((z - 1) * ∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹ + momentError z) := by
  refine (badClassMass_le_saturation_add_cap Y).trans (add_le_add ?_ ?_)
  · exact saturation_bound Y hlambda (candidates Y)
  · exact residueAverage_capped_union_tail_le {p : ℕ | p ≤ P Y}
      (Q_pos Y) hz1 hz2 (fun p _ hp => hp) (candidates Y) (w Y : ℝ)

/-- The actual rest-cap event uses the same high-prime set as `remainderCount`. -/
theorem restCapMass_finite_bound (Y : ℝ) (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hT : ∀ t ∈ candidates Y, (t : ℝ) ≤ N Y)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    restCapMass Y ≤
      6 * (candidates Y).card * z ^ (-(w Y : ℝ)) *
        exp ((z - 1) * primeWindow (windowUpper Y) (3 * N Y) + momentError z) := by
  have h := sample_distinct_tail_le {p : ℕ | windowUpper Y < (p : ℝ)}
    (Q_pos Y) hN (candidates Y) hT (B := (w Y : ℝ)) hz1 hz2
  unfold restCapMass
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  simpa only [Set.mem_ofPred_eq, Nat.cast_lt, primeWindow] using h

theorem small_prime_reciprocal_le (Y : ℝ) (hlambda : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y) :
    (∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹) ≤ 14 * nu Y := by
  have hsub : (P Y).primesLE ⊆ Icc 1 (P Y) := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
  have hh : (∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹) ≤ 1 + log (P Y) := by
    calc
      _ ≤ ∑ p ∈ Icc 1 (P Y), (p : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ ≤ _ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          harmonic_le_one_add_log (P Y)
  linarith [log_P_le_thirteen_nu hlambda hnu]

private theorem saturation_scale_identity {x : ℝ} (hx : 0 < x) :
    x ^ 3 * (2 * x ^ 12) * x ^ (-30 : ℝ) = 2 * x ^ (-15 : ℝ) := by
  calc
    _ = 2 * (x ^ 3 * x ^ 12 * x ^ (-30 : ℝ)) := by ring
    _ = _ := by
      rw [← rpow_natCast x 3, ← rpow_natCast x 12, ← rpow_add hx, ← rpow_add hx]
      norm_num

theorem badClassMass_simple_bound (Y : ℝ) (hlambda : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y)
    (hcard : ((candidates Y).card : ℝ) ≤ lambda Y ^ 3) :
    badClassMass Y ≤
      2 * (lambda Y) ^ (-15 : ℝ) + exp 3 *
        (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y)) := by
  have hlambda0 : 0 < lambda Y := by linarith
  have hs : ((candidates Y).card : ℝ) * P Y * (lambda Y) ^ (-30 : ℝ) ≤
      2 * (lambda Y) ^ (-15 : ℝ) := by
    calc
      _ ≤ lambda Y ^ 3 * (2 * lambda Y ^ 12) * (lambda Y) ^ (-30 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcard (P_le_two_lambda_pow hlambda) (Nat.cast_nonneg _) (by positivity))
          (rpow_nonneg hlambda0.le _)
      _ = _ := saturation_scale_identity hlambda0
  have he : exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹ +
      momentError (3 / 2)) ≤ exp 3 * exp (7 * nu Y) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh := small_prime_reciprocal_le Y hlambda hnu
    norm_num [momentError]
    linarith
  have hc : ((candidates Y).card : ℝ) * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
      exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹ + momentError (3 / 2)) ≤
      exp 3 * (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y)) := by
    calc
      _ ≤ lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
          exp (((3 / 2 : ℝ) - 1) * ∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹ + momentError (3 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
          (exp_pos _).le
      _ ≤ lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * (exp 3 * exp (7 * nu Y)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  exact (badClassMass_finite_bound Y hlambda0 (z := 3 / 2) (by norm_num) (by norm_num)).trans
    (add_le_add hs hc)

theorem restCapMass_simple_bound (Y : ℝ) (hlambda : 1 ≤ lambda Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hcard : ((candidates Y).card : ℝ) ≤ lambda Y ^ 3)
    (hT : ∀ t ∈ candidates Y, (t : ℝ) ≤ N Y)
    (hwindow : primeWindow (windowUpper Y) (3 * N Y) ≤ 6 * nu Y) :
    restCapMass Y ≤ (6 * exp 3) *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y)) := by
  have he : exp (((3 / 2 : ℝ) - 1) * primeWindow (windowUpper Y) (3 * N Y) +
      momentError (3 / 2)) ≤ exp 3 * exp (3 * nu Y) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    norm_num [momentError]
    linarith
  refine (restCapMass_finite_bound Y hN hT (z := 3 / 2) (by norm_num) (by norm_num)).trans ?_
  calc
    _ ≤ 6 * lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
        exp (((3 / 2 : ℝ) - 1) * primeWindow (windowUpper Y) (3 * N Y) + momentError (3 / 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num))
          (by positivity)) (exp_pos _).le
    _ ≤ 6 * lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
        (exp 3 * exp (3 * nu Y)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem cubic_cap_rate_tendsto (C : ℝ) :
    Tendsto (fun Y => lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (C * nu Y))
      atTop (𝓝 0) := by
  simpa only [zero_add, Real.rpow_ofNat] using
    cap_rate_tendsto (z := 3 / 2) (by norm_num) 0 C

theorem badClassMass_tendsto : Tendsto badClassMass atTop (𝓝 0) := by
  have hs : Tendsto (fun Y => 2 * (lambda Y) ^ (-15 : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15)).comp lambda_tendsto).const_mul 2
    simpa only [mul_zero, Function.comp_def] using h
  have hc : Tendsto (fun Y => exp 3 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cubic_cap_rate_tendsto 7).const_mul (exp 3)
  apply squeeze_zero' (Eventually.of_forall badClassMass_nonneg) ?_
    (by simpa only [zero_add] using hs.add hc)
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1,
    eventually_candidates_bounds] with Y hlambda hnu hk
  exact badClassMass_simple_bound Y hlambda hnu hk.1

theorem restCapMass_tendsto : Tendsto restCapMass atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => (6 * exp 3) *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cubic_cap_rate_tendsto 3).const_mul (6 * exp 3)
  obtain ⟨YR, hYR⟩ := remainder_prime_window_threshold
  apply squeeze_zero' (Eventually.of_forall restCapMass_nonneg) ?_ hc
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1, eventually_four_Q_le_N,
    eventually_candidates_bounds, eventually_ge_atTop YR] with Y hlambda hN hk hY
  exact restCapMass_simple_bound Y hlambda hN hk.1 hk.2 (hYR Y hY)

/-- The paper needs the stronger initial-class and rest-cap error scale
`o(λ⁻⁵)`.  The exponential cap estimate permits this fixed extra power. -/
theorem lambda_five_cubic_cap_rate_tendsto (C : ℝ) :
    Tendsto (fun Y => lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (C * nu Y)))
      atTop (𝓝 0) := by
  have h : Tendsto (fun Y => lambda Y ^ 8 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
      exp (C * nu Y)) atTop (𝓝 0) := by
    simpa only [show (5 : ℝ) + 3 = 8 by norm_num, Real.rpow_ofNat] using
      cap_rate_tendsto (z := 3 / 2) (by norm_num) 5 C
  convert h using 1
  funext Y
  ring

private theorem lambda_five_saturation_identity {x : ℝ} (hx : 0 < x) :
    x ^ 5 * (2 * x ^ (-15 : ℝ)) = 2 * x ^ (-10 : ℝ) := by
  calc
    _ = 2 * (x ^ 5 * x ^ (-15 : ℝ)) := by ring
    _ = _ := by
      rw [← rpow_natCast x 5, ← rpow_add hx]
      norm_num

theorem lambda_five_mul_badClassMass_tendsto :
    Tendsto (fun Y => lambda Y ^ 5 * badClassMass Y) atTop (𝓝 0) := by
  have hs : Tendsto (fun Y => 2 * (lambda Y) ^ (-10 : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp
      lambda_tendsto).const_mul 2
    simpa only [mul_zero, Function.comp_def] using h
  have hc : Tendsto (fun Y => exp 3 * (lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (lambda_five_cubic_cap_rate_tendsto 7).const_mul (exp 3)
  apply squeeze_zero' (g := fun Y => 2 * (lambda Y) ^ (-10 : ℝ) +
    exp 3 * (lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y)))) ?_ ?_
    (by simpa only [zero_add] using hs.add hc)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlambda
    exact mul_nonneg (pow_nonneg hlambda _) (badClassMass_nonneg Y)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
      nu_tendsto.eventually_ge_atTop 1, eventually_candidates_bounds]
      with Y hlambda hnu hk
    have h := mul_le_mul_of_nonneg_left (badClassMass_simple_bound Y hlambda hnu hk.1)
      (pow_nonneg (by linarith : 0 ≤ lambda Y) 5)
    rw [mul_add, lambda_five_saturation_identity (by linarith : 0 < lambda Y)] at h
    simpa only [mul_left_comm (lambda Y ^ 5) (exp 3)] using h

theorem lambda_five_mul_restCapMass_tendsto :
    Tendsto (fun Y => lambda Y ^ 5 * restCapMass Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => (6 * exp 3) * (lambda Y ^ 5 *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (lambda_five_cubic_cap_rate_tendsto 3).const_mul (6 * exp 3)
  obtain ⟨YR, hYR⟩ := remainder_prime_window_threshold
  apply squeeze_zero' (g := fun Y => (6 * exp 3) * (lambda Y ^ 5 *
    (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y)))) ?_ ?_ hc
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlambda
    exact mul_nonneg (pow_nonneg hlambda _) (restCapMass_nonneg Y)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1, eventually_four_Q_le_N,
      eventually_candidates_bounds, eventually_ge_atTop YR] with Y hlambda hN hk hY
    have h := mul_le_mul_of_nonneg_left
      (restCapMass_simple_bound Y hlambda hN hk.1 hk.2 (hYR Y hY))
      (pow_nonneg (by linarith : 0 ≤ lambda Y) 5)
    simpa only [mul_left_comm (lambda Y ^ 5) (6 * exp 3)] using h

theorem bad_class_mass_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → badClassMass Y ≤ ε :=
  exception_rate_threshold badClassMass_tendsto ε hε

theorem remainder_cap_mass_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → restCapMass Y ≤ ε :=
  exception_rate_threshold restCapMass_tendsto ε hε

theorem lambda_five_mul_bad_class_mass_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → lambda Y ^ 5 * badClassMass Y ≤ ε :=
  exception_rate_threshold lambda_five_mul_badClassMass_tendsto ε hε

theorem lambda_five_mul_remainder_cap_mass_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y → lambda Y ^ 5 * restCapMass Y ≤ ε :=
  exception_rate_threshold lambda_five_mul_restCapMass_tendsto ε hε

#print axioms badClassMass_finite_bound
#print axioms restCapMass_finite_bound
#print axioms bad_class_mass_threshold
#print axioms remainder_cap_mass_threshold
#print axioms lambda_five_mul_bad_class_mass_threshold
#print axioms lambda_five_mul_remainder_cap_mass_threshold

end LambertDigits.Arithmetic.Model.PaperArray
