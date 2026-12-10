import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-! # Finite deterministic orbits admit a genuine periodic tail model -/

noncomputable section
open Filter

namespace LambertDigits.Pisot.Twist

theorem finite_iterate_periodic_tail {α : Type*} [Finite α]
    (f : α → α) (x : α) :
    ∃ a h : ℕ, 0 < h ∧ Function.IsPeriodicPt f h (f^[a] x) := by
  obtain ⟨m, n, hmn, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · refine ⟨m, n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    change f^[n - m] (f^[m] x) = f^[m] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  · refine ⟨n, m - n, Nat.sub_pos_of_lt hlt, ?_⟩
    change f^[m - n] (f^[n] x) = f^[n] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he

/-- No invertibility assumption is made on the finite transition map. -/
theorem exists_periodic_eventually_eq_iterate {α : Type*} [Finite α]
    (f : α → α) (x : α) :
    ∃ h : ℕ, 0 < h ∧ ∃ p : ℕ → α, Function.Periodic p h ∧
      ∀ᶠ n : ℕ in atTop, f^[n] x = p n := by
  obtain ⟨a, h, hh, hper⟩ := finite_iterate_periodic_tail f x
  let p : ℕ → α := fun n =>
    f^[Int.toNat (((n : ℤ) - (a : ℤ)) % (h : ℤ))] (f^[a] x)
  refine ⟨h, hh, p, ?_, ?_⟩
  · intro n
    dsimp [p]
    congr 2
    push_cast
    rw [show (n : ℤ) + (h : ℤ) - a = (n - a) + h by ring,
      Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
  · filter_upwards [eventually_ge_atTop a] with n hn
    have hc : Int.toNat (((n : ℤ) - (a : ℤ)) % (h : ℤ)) = (n - a) % h := by
      rw [← Int.natCast_sub hn, ← Int.natCast_emod, Int.toNat_natCast]
    dsimp [p]
    rw [hc, hper.iterate_mod_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hn]

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.finite_iterate_periodic_tail
#print axioms LambertDigits.Pisot.Twist.exists_periodic_eventually_eq_iterate
