import LambertDigits.Additive.Model.TameGlobalDecomposition
import LambertDigits.Collision.MarksGlobalRates

/-!
# Costs of the common Omega event

The Omega tail and large square divisors are paid for using existing
finite theorems. The majorant is exactly the existing tauGlobalBeta.
Its limit after multiplication by H/L0 is reused directly. There is
neither conditioning on the good set nor omission of a factor H
after summing over distances.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive.Model

def globalOmegaBad (X u : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun n => ¬globalOmegaGood X u n

/-- Finite union over all offsets, including zero. -/
theorem global_omega_bad_card_le {X u : ℝ} (hP : 1 ≤ P X)
    (S : Finset ℕ) (V : ℕ)
    (hS : ∀ n ∈ S, ∀ b ∈ range (LambertDigits.Collision.H X + 1), 1 ≤ n + b ∧ n + b ≤ V)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((globalOmegaBad X u S).card : ℝ) ≤
      (LambertDigits.Collision.H X + 1 : ℕ) *
        (z ^ (-(w X : ℝ)) * (V : ℝ) *
          exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ outsidePrimes X u),
            (p : ℝ)⁻¹ + momentError z) + (V : ℝ) / P X) := by
  have hpoint (n : ℕ) : (if ¬globalOmegaGood X u n then 1 else 0 : ℝ) ≤
      (if ∃ b ∈ range (LambertDigits.Collision.H X + 1),
        (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + b) : ℝ) then 1 else 0) +
      ∑ b ∈ range (LambertDigits.Collision.H X + 1),
        if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then 1 else 0 := by
    by_cases hg : globalOmegaGood X u n
    · simp only [hg, not_true_eq_false, if_false]
      positivity
    · have hbad : ∃ b ∈ range (LambertDigits.Collision.H X + 1),
          LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) ∨
            w X < OmegaIn (outsidePrimes X u) (n + b) := by
        simpa only [globalOmegaGood, not_forall, not_and_or, not_not, not_le, exists_prop] using hg
      obtain ⟨b, hb, hbad⟩ := hbad
      simp only [hg, not_false_eq_true, if_true]
      rcases hbad with hsquare | hlarge
      · have hsingle : (1 : ℝ) ≤ ∑ c ∈ range (LambertDigits.Collision.H X + 1),
            if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + c) then 1 else 0 := by
          have hh := single_le_sum (s := range (LambertDigits.Collision.H X + 1))
            (f := fun c => if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + c) then (1 : ℝ) else 0)
            (fun c hc => by positivity) hb
          simpa only [hsquare, if_true] using hh
        have hzero : 0 ≤ (if ∃ c ∈ range (LambertDigits.Collision.H X + 1),
            (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + c) : ℝ) then (1 : ℝ) else 0) := by
          positivity
        linarith
      · have hevent : ∃ c ∈ range (LambertDigits.Collision.H X + 1),
            (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + c) : ℝ) := by
          exact ⟨b, hb, by exact_mod_cast hlarge⟩
        simp only [hevent, if_true, le_add_iff_nonneg_right]
        positivity
  have hOmega := weighted_shifted_Omega_tail_le (outsidePrimes X u) S
    (range (LambertDigits.Collision.H X + 1)) (fun _ => (1 : ℝ)) V (β := 1) (B := (w X : ℝ))
    (by norm_num) (by intro n hn; constructor <;> norm_num) hS hz1 hz2
  simp only [one_mul, card_range] at hOmega
  have hSquare : (∑ n ∈ S, ∑ b ∈ range (LambertDigits.Collision.H X + 1),
      if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then (1 : ℝ) else 0) ≤
        (LambertDigits.Collision.H X + 1 : ℕ) * ((V : ℝ) / P X) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ b ∈ range (LambertDigits.Collision.H X + 1), (V : ℝ) / P X :=
        sum_le_sum (fun b hb => sum_largeSquare_shift_le hP S b (fun n hn => hS n hn b hb))
      _ = _ := by simp
  calc
    _ = ∑ n ∈ S, if ¬globalOmegaGood X u n then (1 : ℝ) else 0 := by
      simp only [globalOmegaBad, Finset.sum_boole]
    _ ≤ ∑ n ∈ S,
        ((if ∃ b ∈ range (LambertDigits.Collision.H X + 1),
          (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + b) : ℝ) then 1 else 0) +
        ∑ b ∈ range (LambertDigits.Collision.H X + 1),
          if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then 1 else 0) :=
      sum_le_sum (fun n hn => hpoint n)
    _ = (∑ n ∈ S, if ∃ b ∈ range (LambertDigits.Collision.H X + 1),
          (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + b) : ℝ) then 1 else 0) +
        (∑ n ∈ S, ∑ b ∈ range (LambertDigits.Collision.H X + 1),
          if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then 1 else 0) := sum_add_distrib
    _ ≤ _ := by
      have hh := add_le_add hOmega hSquare
      convert hh using 1 <;> first | rfl | ring

def globalOmegaException (X u : ℝ) : ℝ :=
  ((globalOmegaBad X u (Ioc ⌊u⌋₊ ⌊2 * u⌋₊)).card : ℝ) / u

theorem global_omega_exception_nonneg (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ globalOmegaException X u := by
  unfold globalOmegaException
  positivity

theorem global_omega_bad_indicator_sum (X u : ℝ) :
    (∑ n ∈ LambertDigits.Arithmetic.Model.sample u, if globalOmegaGood X u n then (0 : ℝ) else 1) =
      ((globalOmegaBad X u (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) := by
  rw [globalOmegaBad, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hg : globalOmegaGood X u n <;>
    simp only [hg, not_true_eq_false, not_false_eq_true, if_true, if_false]

theorem global_omega_exception_moment_le {X u : ℝ} (hP : 1 ≤ P X)
    (hu : 1 ≤ u) (hH : (LambertDigits.Collision.H X : ℝ) ≤ u)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    globalOmegaException X u ≤
      3 * (LambertDigits.Collision.H X + 1 : ℕ) * z ^ (-(w X : ℝ)) *
        exp ((z - 1) * outsidePrimeSum X u + momentError z) +
          3 * (LambertDigits.Collision.H X + 1 : ℕ) / P X := by
  have hu0 : 0 < u := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hs : ∀ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, ∀ b ∈ range (LambertDigits.Collision.H X + 1),
      1 ≤ n + b ∧ n + b ≤ ⌊3 * u⌋₊ := by
    intro n hn b hb
    have hnn := mem_Ioc.mp hn
    have hbb : b ≤ LambertDigits.Collision.H X := by have hh := mem_range.mp hb; omega
    refine ⟨by omega, ?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3 * u)).mpr
    have hnu : (n : ℝ) ≤ 2 * u :=
      (by exact_mod_cast hnn.2 : (n : ℝ) ≤ ⌊2 * u⌋₊).trans (Nat.floor_le (by positivity))
    have hbu : (b : ℝ) ≤ u :=
      (by exact_mod_cast hbb : (b : ℝ) ≤ LambertDigits.Collision.H X).trans hH
    push_cast
    linarith
  have hh := global_omega_bad_card_le (X := X) (u := u) hP
    (Ioc ⌊u⌋₊ ⌊2 * u⌋₊) ⌊3 * u⌋₊ hs hz1 hz2
  have hfloor : (⌊3 * u⌋₊ : ℝ) ≤ 3 * u := Nat.floor_le (by positivity)
  calc
    globalOmegaException X u ≤
        ((LambertDigits.Collision.H X + 1 : ℕ) * (z ^ (-(w X : ℝ)) * (⌊3 * u⌋₊ : ℝ) *
          exp ((z - 1) * outsidePrimeSum X u + momentError z) + (⌊3 * u⌋₊ : ℝ) / P X)) / u :=
      div_le_div_of_nonneg_right hh hu0.le
    _ ≤ ((LambertDigits.Collision.H X + 1 : ℕ) * (z ^ (-(w X : ℝ)) * (3 * u) *
          exp ((z - 1) * outsidePrimeSum X u + momentError z) + (3 * u) / P X)) / u := by
      gcongr
    _ = _ := by field_simp

/-- The same already established majorant holds for the new actual exception. -/
theorem global_omega_exception_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      globalOmegaException X u ≤ tauGlobalBeta X := by
  filter_upwards [outside_prime_sum_uniform, eventually_H_le_sqrt,
    tendsto_sqrt_atTop.eventually_ge_atTop 1, lambda_tendsto.eventually_ge_atTop 1]
    with X hsum hH hsqrt hlam
  intro u hu
  have hP : 1 ≤ P X := by
    exact_mod_cast ((one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (12 : ℕ)).trans (Nat.le_ceil _))
  refine (global_omega_exception_moment_le hP (hsqrt.trans hu) (hH.trans hu)
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)).trans ?_
  unfold tauGlobalBeta globalBeta
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hh := hsum u hu
  nlinarith

/-- The entire distance sum pays H/L0 times the common exception. -/
theorem global_omega_exception_kernel_cost_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      (LambertDigits.Collision.H X : ℝ) * globalOmegaException X u / L₀ X ≤ ε := by
  filter_upwards [global_omega_exception_uniform,
    H_mul_tauGlobalBeta_div_L₀_tendsto.eventually (ge_mem_nhds hε),
    lambda_tendsto.eventually_ge_atTop 0] with X hbad hlimit hlam
  intro u hu
  refine le_trans ?_ hlimit
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hbad u hu) (Nat.cast_nonneg _)) (rpow_nonneg hlam _)

#print axioms global_omega_bad_card_le
#print axioms global_omega_exception_moment_le
#print axioms global_omega_exception_uniform
#check @global_omega_exception_kernel_cost_uniform
#print axioms global_omega_exception_kernel_cost_uniform

end LambertDigits.Additive.Model
