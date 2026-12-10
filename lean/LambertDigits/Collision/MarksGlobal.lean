import LambertDigits.Collision.MarksDecomposition
import LambertDigits.Collision.PeriodicMarks

/-!
# The quantitative global marked exception

A single event covers all shifts.
A large square divisor costs 1/P per source; the outer exponent
remainder is controlled by the established Ω moment.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model Real
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def tauGlobalBad (X u : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun n => ¬tauGlobalGood X u n

theorem tau_global_bad_card_le {X u : ℝ} (hP : 1 ≤ P X)
    (S : Finset ℕ) (V : ℕ)
    (hS : ∀ n ∈ S, ∀ b ∈ range (H X + 1), 1 ≤ n + b ∧ n + b ≤ V)
    {z : ℝ} (hz1 : 1 < z) (hz2 : z < 2) :
    ((tauGlobalBad X u S).card : ℝ) ≤
      (H X + 1 : ℕ) *
        (z ^ (-(w X : ℝ)) * (V : ℝ) *
          exp ((z - 1) * ∑ p ∈ V.primesLE.filter (fun p => p ∈ outsidePrimes X u),
            (p : ℝ)⁻¹ + momentError z) + (V : ℝ) / P X) := by
  have hpoint (n : ℕ) : (if ¬tauGlobalGood X u n then 1 else 0 : ℝ) ≤
      (if ∃ b ∈ range (H X + 1), (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + b) : ℝ)
        then 1 else 0) +
      ∑ b ∈ range (H X + 1), if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then 1 else 0 := by
    by_cases hg : tauGlobalGood X u n
    · simp only [hg, not_true_eq_false, if_false]
      positivity
    · have hbad : ∃ b ∈ range (H X + 1),
          LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) ∨ w X < tauOutsideExponent X u (n + b) := by
        simpa only [tauGlobalGood, not_forall, not_and_or, not_not, not_le, exists_prop] using hg
      obtain ⟨b, hb, hbad⟩ := hbad
      simp only [hg, not_false_eq_true, if_true]
      rcases hbad with hsquare | hlarge
      · have hsingle : (1 : ℝ) ≤ ∑ c ∈ range (H X + 1),
            if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + c) then 1 else 0 := by
          have hh := single_le_sum (s := range (H X + 1))
            (f := fun c => if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + c) then (1 : ℝ) else 0)
            (fun c hc => by positivity) hb
          simpa only [hsquare, if_true] using hh
        have hzero : 0 ≤ (if ∃ c ∈ range (H X + 1),
            (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + c) : ℝ) then (1 : ℝ) else 0) := by
          positivity
        linarith
      · have hevent : ∃ c ∈ range (H X + 1),
            (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + c) : ℝ) := by
          refine ⟨b, hb, ?_⟩
          exact_mod_cast hlarge.trans_le (tau_outside_exponent_le_omega X u (n + b))
        simp only [hevent, if_true, le_add_iff_nonneg_right]
        positivity
  have hOmega := weighted_shifted_Omega_tail_le (outsidePrimes X u) S
    (range (H X + 1)) (fun _ => (1 : ℝ)) V (β := 1) (B := (w X : ℝ))
    (by norm_num) (by intro n hn; constructor <;> norm_num) hS hz1 hz2
  simp only [one_mul, card_range] at hOmega
  have hSquare : (∑ n ∈ S, ∑ b ∈ range (H X + 1),
      if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then (1 : ℝ) else 0) ≤
        (H X + 1 : ℕ) * ((V : ℝ) / P X) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ b ∈ range (H X + 1), (V : ℝ) / P X := by
        exact sum_le_sum (fun b hb => sum_largeSquare_shift_le hP S b (fun n hn => hS n hn b hb))
      _ = _ := by simp
  calc
    _ = ∑ n ∈ S, if ¬tauGlobalGood X u n then (1 : ℝ) else 0 := by
      simp only [tauGlobalBad, Finset.sum_boole]
    _ ≤ ∑ n ∈ S,
        ((if ∃ b ∈ range (H X + 1), (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + b) : ℝ)
          then 1 else 0) +
        ∑ b ∈ range (H X + 1), if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then 1 else 0) :=
      sum_le_sum (fun n hn => hpoint n)
    _ = (∑ n ∈ S, if ∃ b ∈ range (H X + 1),
          (w X : ℝ) < (OmegaIn (outsidePrimes X u) (n + b) : ℝ) then 1 else 0) +
        (∑ n ∈ S, ∑ b ∈ range (H X + 1),
          if LambertDigits.Digits.Laws.HasLargeSquare (P X) (n + b) then 1 else 0) := sum_add_distrib
    _ ≤ _ := by
      have hh := add_le_add hOmega hSquare
      convert hh using 1 <;> first | rfl | ring

#print axioms tau_global_bad_card_le

end LambertDigits.Collision
