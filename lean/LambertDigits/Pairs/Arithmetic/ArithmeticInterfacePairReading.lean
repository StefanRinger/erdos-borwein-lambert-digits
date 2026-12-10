import LambertDigits.Poisson.Hits.PairsSymmetry
import LambertDigits.Arithmetic.Model.CollisionTransferSharp

/-! # Finite pair reading for the arithmetic interface

Finite source-transfer identities; no low-frequency arithmetic import is needed.
-/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:arith-interface (Proposition 3.3(i)).
The existing pair-reading bound applies to every finite ordered
source relation. The relation itself carries no arithmetic assumptions. -/
theorem pair_window_mean_le (S : Finset ℕ) (T : Finset (ℕ × ℕ))
    (position : ℕ → ℕ) (weight : ℕ → ℝ) (count : ℕ → ℕ)
    (L : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hw : ∀ n ∈ S, 0 ≤ weight n)
    (hord : ∀ p ∈ T, p.1 < p.2)
    (hatom : ∀ m : ℕ, (∑ n ∈ S with position n = m, weight n) ≤ β)
    (hcount : ∀ n ∈ S, count n ≤
      (T.filter (fun p => position n < p.1 ∧ p.2 ≤ position n + L)).card) :
    (∑ n ∈ S, weight n * count n) ≤ (L : ℝ) * β * T.card := by
  calc
    _ ≤ ∑ n ∈ S, weight n *
        ((T.filter (fun p => position n < p.1 ∧ p.2 ≤ position n + L)).card : ℝ) :=
      sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
        (by exact_mod_cast hcount n hn) (hw n hn))
    _ = ∑ p ∈ T, ∑ n ∈ S, weight n *
        if position n < p.1 ∧ p.2 ≤ position n + L then 1 else 0 := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _p ∈ T, (L : ℝ) * β :=
      sum_le_sum (fun p hp => pair_read_mass_le S position weight L p.1 p.2 β
        hβ hw hatom (hord p hp))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end LambertDigits.NumberFields.Galois
