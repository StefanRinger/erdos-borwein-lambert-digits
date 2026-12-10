import LambertDigits.Primes.Shifted.Definitions

/-! # Exact finite covering by divisor-cofactor pairs -/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: a divisor event with an additional cofactor condition.
-/
def divisorCofactorClass (S : Set ℕ) (X Y : ℕ) (P : ℕ → ℕ → Prop) : Finset ℕ :=
  (Icc 1 X).filter (fun n => ∃ a ∈ S, Y < a ∧ a ∣ n ∧ P a (n / a))

/-- `lem:ew`: the actual divisor event is covered by its finite cofactor prefixes.
-/
theorem divisorCofactorClass_card_le (S : Set ℕ) (X Y : ℕ) (P : ℕ → ℕ → Prop) :
    (divisorCofactorClass S X Y P).card ≤
      ∑ a ∈ (Ioc Y X).filter (fun a => a ∈ S),
        ((Icc 1 (X / a)).filter (P a)).card := by
  let A := (Ioc Y X).filter (fun a => a ∈ S)
  let E : ℕ → Finset ℕ := fun a => ((Icc 1 (X / a)).filter (P a)).image (fun m => a * m)
  have hs : divisorCofactorClass S X Y P ⊆ A.biUnion E := by
    intro n hn
    obtain ⟨hnI, a, haS, haY, han, hP⟩ := mem_filter.mp hn
    have hn0 : 0 < n := (mem_Icc.mp hnI).1
    have ha0 : 0 < a := by omega
    have haX : a ≤ X := (Nat.le_of_dvd hn0 han).trans (mem_Icc.mp hnI).2
    apply mem_biUnion.mpr
    refine ⟨a, mem_filter.mpr ⟨mem_Ioc.mpr ⟨haY, haX⟩, haS⟩, ?_⟩
    apply mem_image.mpr
    refine ⟨n / a, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hP⟩, Nat.mul_div_cancel' han⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn0 han) ha0
    · exact Nat.div_le_div_right (mem_Icc.mp hnI).2
  refine (card_le_card hs).trans ((card_biUnion_le).trans ?_)
  exact sum_le_sum fun a ha => card_image_le

/-- `lem:ew`: the union bound for ordinary supported multiples.
-/
theorem multiplesCount_le_reciprocal (S : Set ℕ) (X Y : ℕ) :
    (multiplesCount S X Y : ℝ) ≤
      (X : ℝ) * ∑ a ∈ (Ioc Y X).filter (fun a => a ∈ S), (1 : ℝ) / a := by
  have hid : multiplesCount S X Y = (divisorCofactorClass S X Y (fun _ _ => True)).card := by
    simp [multiplesCount, divisorCofactorClass]
  rw [hid]
  have hh := divisorCofactorClass_card_le S X Y (fun _ _ => True)
  simp only [filter_true, Nat.card_Icc, Nat.add_sub_cancel] at hh
  have hhR : ((divisorCofactorClass S X Y (fun _ _ => True)).card : ℝ) ≤
      ∑ a ∈ (Ioc Y X).filter (fun a => a ∈ S), ((X / a : ℕ) : ℝ) := by exact_mod_cast hh
  refine hhR.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  simpa only [one_div, div_eq_mul_inv, one_mul] using (Nat.cast_div_le (m := X) (n := a) (α := ℝ))

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.divisorCofactorClass_card_le
#print axioms LambertDigits.Primes.Shifted.multiplesCount_le_reciprocal
