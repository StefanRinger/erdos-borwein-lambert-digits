import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Basic
import Mathlib.Tactic.Ring

/-!
# Entropy cost of the relative residue lift

The additional residue digit lies in `Fin k₀`. For every finite weighted
sample, adjoining this digit increases Shannon entropy by at most
`log₂ k₀`; no independence is assumed.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Pisot.Twist

theorem entropy_fin_lift {Ω α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample Ω) (W : Ω → α) {k₀ : ℕ}
    (r : Ω → Fin k₀) :
    S.H (fun n => (r n, W n)) ≤ S.H W + Real.logb 2 (k₀ : ℝ) := by
  have hfiber (b : α) :
      ((S.s.image fun n => (r n, W n)).filter fun p => p.2 = b).card ≤ k₀ := by
    let T := (S.s.image fun n => (r n, W n)).filter fun p => p.2 = b
    have hinj : Set.InjOn Prod.fst (↑T : Set (Fin k₀ × α)) := by
      intro x hx y hy hxy
      apply Prod.ext hxy
      exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    calc
      T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin k₀)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k₀ := by simp
  have h := S.H_pair_le r W k₀ hfiber
  apply le_of_mul_le_mul_right (a := Real.log 2) ?_
    LambertDigits.Averages.Sample.log_two_pos'
  calc
    S.H (fun n => (r n, W n)) * Real.log 2
        ≤ S.H W * Real.log 2 + Real.log (k₀ : ℝ) := h
    _ = (S.H W + Real.logb 2 (k₀ : ℝ)) * Real.log 2 := by
      rw [add_mul, Real.logb, div_mul_cancel₀ _ (ne_of_gt
        LambertDigits.Averages.Sample.log_two_pos')]

theorem entropy_fin_lift_pair {Ω α : Type*} [DecidableEq α]
    (S : LambertDigits.Averages.Sample Ω) (W : Ω → α) {k₀ : ℕ}
    (r : Ω → Fin k₀) :
    S.H (fun n => (W n, r n)) ≤ S.H W + Real.logb 2 (k₀ : ℝ) := by
  apply (S.H_le_of_determined (fun n => (W n, r n))
    (fun n => (r n, W n)) ?_).trans (entropy_fin_lift S W r)
  intro i hi j hj h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.entropy_fin_lift
#print axioms LambertDigits.Pisot.Twist.entropy_fin_lift_pair
