import LambertDigits.Additive.Model.TameInitialClasses
import LambertDigits.Additive.Model.TameCandidates
import LambertDigits.Arithmetic.Model.ClassesExceptions

/-!
# Finite exceptional costs for the C-dependent candidates

All three masses are the actual events on the enlarged candidate set.
The finite union, moment, and periodicity estimates are instantiated
with this set; the original total masses are not used.
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

set_option backward.isDefEq.respectTransparency false

def badClassMass (C : ℕ) (Y : ℝ) : ℝ :=
  ∑ s : Fin (Q Y), initialWeight Y s *
    if ¬goodClass C Y s then (1 : ℝ) else 0

def squareMass (C : ℕ) (Y : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n *
    if ∃ t ∈ TameParameters.candidates C Y, ∃ p : ℕ,
      p.Prime ∧ P Y < p ∧ p ^ 2 ∣ n + t then (1 : ℝ) else 0

def restCapMass (C : ℕ) (Y : ℝ) : ℝ :=
  ∑ n ∈ probe Y, totalWeight Y n *
    if ∃ t ∈ TameParameters.candidates C Y, w Y <
      ((n + t).primeFactors.filter (fun p : ℕ => windowUpper Y < (p : ℝ))).card
    then (1 : ℝ) else 0

theorem badClassMass_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ badClassMass C Y := by
  apply sum_nonneg
  intro s hs
  exact mul_nonneg (initial_weight_nonneg Y s) (by split_ifs <;> norm_num)

theorem squareMass_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ squareMass C Y := by
  apply sum_nonneg
  intro n hn
  rw [total_weight_eq_point_mass]
  exact mul_nonneg (point_mass_nonneg _ _ _) (by split_ifs <;> norm_num)

theorem restCapMass_nonneg (C : ℕ) (Y : ℝ) : 0 ≤ restCapMass C Y := by
  apply sum_nonneg
  intro n hn
  rw [total_weight_eq_point_mass]
  exact mul_nonneg (point_mass_nonneg _ _ _) (by split_ifs <;> norm_num)

/-- The definition adapter is established for all new candidates. -/
theorem badClassMass_le_saturation_add_cap (C : ℕ) (Y : ℝ) :
    badClassMass C Y ≤
      residueAverage (Q Y) (fun s =>
        if ∃ t ∈ TameParameters.candidates C Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s + t then (1 : ℝ) else 0) +
      residueAverage (Q Y) (fun s =>
        if ∃ t ∈ TameParameters.candidates C Y,
          (w Y : ℝ) < (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s + t)) : ℝ)
        then (1 : ℝ) else 0) := by
  have hOmega (s t : ℕ) : ArithmeticFunction.cardFactors (Nat.gcd (Q Y) (s + t)) =
      OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s + t)) := by
    rw [← OmegaIn_univ_eq_cardFactors]
    exact OmegaIn_univ_gcd_eq_bounded (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ)
  have hsite (s : Fin (Q Y)) :
      (if ¬goodClass C Y s then (1 : ℝ) else 0) ≤
        (if ∃ t ∈ TameParameters.candidates C Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s.val + t then (1 : ℝ) else 0) +
        (if ∃ t ∈ TameParameters.candidates C Y, (w Y : ℝ) <
          (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ)
          then (1 : ℝ) else 0) := by
    by_cases hs : ∃ t ∈ TameParameters.candidates C Y, ∃ p ∈ (P Y).primesLE,
        p ^ exponentQ Y p ∣ s.val + t
    · rw [if_pos hs]
      split_ifs <;> norm_num
    by_cases hc : ∃ t ∈ TameParameters.candidates C Y, (w Y : ℝ) <
        (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ)
    · rw [if_pos hc]
      split_ifs <;> norm_num
    have hg : goodClass C Y s := by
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
        ((if ∃ t ∈ TameParameters.candidates C Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s.val + t then (1 : ℝ) else 0) +
        (if ∃ t ∈ TameParameters.candidates C Y, (w Y : ℝ) <
          (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s.val + t)) : ℝ)
          then (1 : ℝ) else 0)) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsite s) (initial_weight_nonneg Y s)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [initial_weight_residue_average Y
        (fun s => if ∃ t ∈ TameParameters.candidates C Y, ∃ p ∈ (P Y).primesLE,
          p ^ exponentQ Y p ∣ s + t then (1 : ℝ) else 0),
        initial_weight_residue_average Y
        (fun s => if ∃ t ∈ TameParameters.candidates C Y, (w Y : ℝ) <
          (OmegaIn {p : ℕ | p ≤ P Y} (Nat.gcd (Q Y) (s + t)) : ℝ)
          then (1 : ℝ) else 0)]

theorem badClassMass_finite_bound (C : ℕ) (Y : ℝ) (hlambda : 0 < lambda Y)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    badClassMass C Y ≤
      ((TameParameters.candidates C Y).card : ℝ) * P Y * (lambda Y) ^ (-30 : ℝ) +
      ((TameParameters.candidates C Y).card : ℝ) * z ^ (-(w Y : ℝ)) *
        exp ((z - 1) * ∑ p ∈ (P Y).primesLE, (p : ℝ)⁻¹ + momentError z) := by
  refine (badClassMass_le_saturation_add_cap C Y).trans (add_le_add ?_ ?_)
  · exact saturation_bound Y hlambda (TameParameters.candidates C Y)
  · exact residueAverage_capped_union_tail_le {p : ℕ | p ≤ P Y}
      (Q_pos Y) hz1 hz2 (fun p _ hp => hp) (TameParameters.candidates C Y) (w Y : ℝ)

theorem squareMass_le (C : ℕ) {Y : ℝ} (hP : 0 < P Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hT : ∀ t ∈ TameParameters.candidates C Y, (t : ℝ) ≤ N Y) :
    squareMass C Y ≤ 6 * (TameParameters.candidates C Y).card / (P Y : ℝ) := by
  unfold squareMass
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  exact sample_large_squares_le (Q_pos Y) hP hN (TameParameters.candidates C Y) hT

theorem restCapMass_finite_bound (C : ℕ) (Y : ℝ)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hT : ∀ t ∈ TameParameters.candidates C Y, (t : ℝ) ≤ N Y)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    restCapMass C Y ≤
      6 * (TameParameters.candidates C Y).card * z ^ (-(w Y : ℝ)) *
        exp ((z - 1) * primeWindow (windowUpper Y) (3 * N Y) + momentError z) := by
  have h := sample_distinct_tail_le {p : ℕ | windowUpper Y < (p : ℝ)}
    (Q_pos Y) hN (TameParameters.candidates C Y) hT (B := (w Y : ℝ)) hz1 hz2
  unfold restCapMass
  simp_rw [total_weight_eq_point_mass]
  rw [sample_eq_sample]
  simpa only [Set.mem_ofPred_eq, Nat.cast_lt, primeWindow] using h

private theorem saturation_scale_identity {x : ℝ} (hx : 0 < x) :
    x ^ 3 * (2 * x ^ 12) * x ^ (-30 : ℝ) = 2 * x ^ (-15 : ℝ) := by
  calc
    _ = 2 * (x ^ 3 * x ^ 12 * x ^ (-30 : ℝ)) := by ring
    _ = _ := by
      rw [← rpow_natCast x 3, ← rpow_natCast x 12, ← rpow_add hx, ← rpow_add hx]
      norm_num

theorem badClassMass_simple_bound (C : ℕ) (Y : ℝ)
    (hlambda : 1 ≤ lambda Y) (hnu : 1 ≤ nu Y)
    (hcard : ((TameParameters.candidates C Y).card : ℝ) ≤ lambda Y ^ 3) :
    badClassMass C Y ≤
      2 * (lambda Y) ^ (-15 : ℝ) + exp 3 *
        (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (7 * nu Y)) := by
  have hlambda0 : 0 < lambda Y := by linarith
  have hs : ((TameParameters.candidates C Y).card : ℝ) * P Y *
      (lambda Y) ^ (-30 : ℝ) ≤ 2 * (lambda Y) ^ (-15 : ℝ) := by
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
  have hc : ((TameParameters.candidates C Y).card : ℝ) * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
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
  exact (badClassMass_finite_bound C Y hlambda0
    (z := 3 / 2) (by norm_num) (by norm_num)).trans (add_le_add hs hc)

theorem restCapMass_simple_bound (C : ℕ) (Y : ℝ)
    (hlambda : 0 ≤ lambda Y)
    (hN : 4 * (Q Y : ℝ) ≤ N Y)
    (hcard : ((TameParameters.candidates C Y).card : ℝ) ≤ lambda Y ^ 3)
    (hT : ∀ t ∈ TameParameters.candidates C Y, (t : ℝ) ≤ N Y)
    (hwindow : primeWindow (windowUpper Y) (3 * N Y) ≤ 6 * nu Y) :
    restCapMass C Y ≤ (6 * exp 3) *
      (lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) * exp (3 * nu Y)) := by
  have he : exp (((3 / 2 : ℝ) - 1) * primeWindow (windowUpper Y) (3 * N Y) +
      momentError (3 / 2)) ≤ exp 3 * exp (3 * nu Y) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    norm_num [momentError]
    linarith
  refine (restCapMass_finite_bound C Y hN hT
    (z := 3 / 2) (by norm_num) (by norm_num)).trans ?_
  calc
    _ ≤ 6 * lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
        exp (((3 / 2 : ℝ) - 1) * primeWindow (windowUpper Y) (3 * N Y) + momentError (3 / 2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num))
          (by positivity)) (exp_pos _).le
    _ ≤ 6 * lambda Y ^ 3 * (3 / 2 : ℝ) ^ (-(w Y : ℝ)) *
        (exp 3 * exp (3 * nu Y)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

#print axioms badClassMass_finite_bound
#print axioms squareMass_le
#print axioms restCapMass_finite_bound

end LambertDigits.Additive.Model.TameModel
