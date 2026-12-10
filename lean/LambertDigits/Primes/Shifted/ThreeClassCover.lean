import LambertDigits.Primes.Shifted.RareClass
import LambertDigits.Primes.Shifted.SmallCofactorClass
import LambertDigits.Primes.Shifted.LargeCofactorClass
import LambertDigits.Primes.Shifted.ExcessClass

/-! # The complete arithmetic three-class covering

`lem:ew`: the second class is split at the square root only to
apply the two already proved estimates in their valid ranges.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: every actual large supported divisor belongs to one
of the three classes, with the second class split at sqrt(X).
-/
theorem threeClass_cover (S : Set ℕ) {ε : ℝ} (hε : 0 < ε) (hεU : ε ≤ 1 / 2)
    (X Y : ℕ) (hY : 3 ≤ Y) :
    (Icc 1 X).filter (fun n => ∃ a ∈ S, Y < a ∧ a ∣ n) ⊆
      ((rareClass S X Y ε ∪ smallCofactorClass S X Y (1 - ε / 2)) ∪
        largeCofactorClass S X (1 - ε / 2)) ∪ excessClass X Y (1 + ε / 2) := by
  intro n hn
  obtain ⟨hnI, a, haS, haY, han⟩ := mem_filter.mp hn
  have hn0 : 0 < n := (mem_Icc.mp hnI).1
  have hnX : n ≤ X := (mem_Icc.mp hnI).2
  have ha0 : 0 < a := by omega
  have haX : a ≤ X := (Nat.le_of_dvd hn0 han).trans hnX
  have hm0 : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn0 han) ha0
  by_cases hrare : (cardFactors a : ℝ) ≤ ε * Real.log (Real.log (a : ℝ))
  · apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    exact mem_filter.mpr ⟨hnI, a, ⟨haS, hrare⟩, haY, han, trivial⟩
  · by_cases hlow : (smallOmega a (n / a) : ℝ) ≤
        (1 - ε / 2) * Real.log (Real.log (a : ℝ))
    · by_cases hasmall : a ≤ Nat.sqrt X
      · apply mem_union_left
        apply mem_union_left
        apply mem_union_right
        exact mem_filter.mpr ⟨hnI, a, ⟨haS, hasmall⟩, haY, han, hlow⟩
      · have hfactor : n = a * (n / a) := (Nat.mul_div_cancel' han).symm
        have hsqrt : n / a ≤ Nat.sqrt X := by
          rcases Nat.le_sqrt_of_eq_mul hfactor with hleft | hright
          · exact False.elim (hasmall (hleft.trans (Nat.sqrt_le_sqrt hnX)))
          · exact hright.trans (Nat.sqrt_le_sqrt hnX)
        have hma : n / a ≤ a := hsqrt.trans (le_of_not_ge hasmall)
        have hfull : smallOmega a (n / a) = cardFactors (n / a) := smallOmega_eq_cardFactors hma
        have hl : Real.log (a : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast haX)
        have hll : Real.log (Real.log (a : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < a by omega))) hl
        have hΩ : (cardFactors (n / a) : ℝ) ≤ (1 - ε / 2) * Real.log (Real.log (X : ℝ)) := by
          rw [hfull] at hlow
          exact hlow.trans (mul_le_mul_of_nonneg_left hll (by linarith))
        have hmdiv : n / a ∣ n := ⟨a, by simpa only [mul_comm] using hfactor⟩
        have hquot : n / (n / a) = a := by
          nth_rw 1 [hfactor]
          exact Nat.mul_div_cancel _ hm0
        apply mem_union_left
        apply mem_union_right
        exact mem_filter.mpr ⟨hnI, n / a, ⟨hsqrt, hΩ⟩, hm0, hmdiv, by simpa only [hquot] using haS⟩
    · have hΩ : smallOmega a n = cardFactors a + smallOmega a (n / a) := by
        nth_rw 1 [← Nat.mul_div_cancel' han]
        rw [smallOmega_mul a ha0.ne' hm0.ne', smallOmega_eq_cardFactors (le_refl a)]
      have hlarge : (1 + ε / 2) * Real.log (Real.log (a : ℝ)) < (smallOmega a n : ℝ) := by
        rw [hΩ, Nat.cast_add]
        have h1 := lt_of_not_ge hrare
        have h2 := lt_of_not_ge hlow
        nlinarith
      apply mem_union_right
      exact mem_filter.mpr ⟨hnI, a, haY, haX, hlarge⟩

/-- `lem:ew`: the finite cardinal bound supplied by the three-class covering.
-/
theorem threeClass_card_bound (S : Set ℕ) {ε : ℝ} (hε : 0 < ε) (hεU : ε ≤ 1 / 2)
    (X Y : ℕ) (hY : 3 ≤ Y) :
    multiplesCount S X Y ≤
      (rareClass S X Y ε).card + (smallCofactorClass S X Y (1 - ε / 2)).card +
        (largeCofactorClass S X (1 - ε / 2)).card + (excessClass X Y (1 + ε / 2)).card := by
  have hh := card_le_card (threeClass_cover S hε hεU X Y hY)
  exact hh.trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.threeClass_cover
#print axioms LambertDigits.Primes.Shifted.threeClass_card_bound
