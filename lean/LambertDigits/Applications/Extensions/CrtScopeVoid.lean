

import LambertDigits.Applications.Extensions.CrtScopeLocals
import LambertDigits.Foundations.Entropy.RoughnessMoments

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:additive-shift-scope (Remark 4.3), the exact candidate
periodic density, before its separate CRT counting interpretation. -/
theorem crtScopeVoidFraction :
    (1 : ℝ) - (3 / 4) * (8 / 9) * (24 / 25) * (48 / 49) = 457 / 1225 := by
  norm_num

/-- Paper: rem:additive-shift-scope (Remark 4.3), the periodic union
whose actual members are void sites. -/
def crtScopeVoid (m : ℕ) : Prop := 4 ∣ m ∨ 9 ∣ m ∨ 25 ∣ m ∨ 49 ∣ m

/-- Paper: rem:additive-shift-scope (Remark 4.3), literal inclusion of
the periodic union in the zero-multiplicity set; no model fiber is used. -/
theorem crtScopeVoidHasZeroMultiplicity {m : ℕ} (hm : crtScopeVoid m) :
    LambertDigits.Additive.Model.H crtScopeShift m = 0 := by
  apply (LambertDigits.Additive.Model.H_eq_zero_iff crtScopeShift m).2
  intro n hn heq
  have hh : n + crtScopeShift n = m := heq
  rcases hm with h4 | h9 | h25 | h49
  · exact crtScopeHeightAvoidsSquare n 2 (by omega) (Or.inl rfl)
      (by simpa [hh] using h4)
  · exact crtScopeHeightAvoidsSquare n 3 (by omega) (Or.inr (Or.inl rfl))
      (by simpa [hh] using h9)
  · exact crtScopeHeightAvoidsSquare n 5 (by omega) (Or.inr (Or.inr (Or.inl rfl)))
      (by simpa [hh] using h25)
  · exact crtScopeHeightAvoidsSquare n 7 (by omega) (Or.inr (Or.inr (Or.inr rfl)))
      (by simpa [hh] using h49)

/-- Paper: rem:additive-shift-scope (Remark 4.3), the actual period. -/
theorem crtScopeVoidPeriodic (n : ℕ) : crtScopeVoid (n + 44100) ↔ crtScopeVoid n := by
  simp [crtScopeVoid, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]

/-- Paper: rem:additive-shift-scope (Remark 4.3), exact cardinality of
one residue period, derived by CRT rather than enumerating 44100 values. -/
theorem crtScopeVoidPeriodCard : ((range 44100).filter crtScopeVoid).card = 16452 := by
  let P : Finset ℕ := {4, 9, 25, 49}
  let A : ℕ → Finset ℕ := fun q => (range q).erase 0
  have hs : ∀ q ∈ P, q ≠ 0 := by
    intro q hq
    simp only [P, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  have hp : Set.Pairwise (↑P : Set ℕ) (fun q r => Nat.Coprime q r) := by
    intro q hq r hr hne
    simp only [Finset.mem_coe, P, mem_insert, mem_singleton] at hq hr
    rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;> norm_num at *
  have hA : ∀ q ∈ P, A q ⊆ range q := fun _ _ => erase_subset _ _
  have hc := LambertDigits.Foundations.Entropy.Roughness.card_crtResidueSet P id A hs hp hA
  have hset : LambertDigits.Foundations.Entropy.Roughness.crtResidueSet P id A =
      (range 44100).filter (fun m => ¬ crtScopeVoid m) := by
    ext m
    have h4 : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    have h9 : m % 9 < 9 := Nat.mod_lt m (by norm_num)
    have h25 : m % 25 < 25 := Nat.mod_lt m (by norm_num)
    have h49 : m % 49 < 49 := Nat.mod_lt m (by norm_num)
    simp [LambertDigits.Foundations.Entropy.Roughness.crtResidueSet, P, A, crtScopeVoid,
      Nat.dvd_iff_mod_eq_zero, h4, h9, h25, h49]
  have hc' : ((range 44100).filter (fun m => ¬ crtScopeVoid m)).card = 27648 := by
    rw [← hset, hc]
    norm_num [P, A]
  have hpartition := (range 44100).card_filter_add_card_filter_not crtScopeVoid
  rw [hc', card_range] at hpartition
  exact Nat.add_right_cancel (hpartition.trans (by norm_num : 44100 = 16452 + 27648))

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.crtScopeVoidFraction
#print axioms LambertDigits.Applications.Extensions.crtScopeVoidHasZeroMultiplicity
#print axioms LambertDigits.Applications.Extensions.crtScopeVoidPeriodic
#print axioms LambertDigits.Applications.Extensions.crtScopeVoidPeriodCard
