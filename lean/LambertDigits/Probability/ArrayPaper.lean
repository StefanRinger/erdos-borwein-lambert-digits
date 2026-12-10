import LambertDigits.Probability.ArrayWindow

/-!
# Paper formulations of the array limits with literal little-o assumptions

A one-sided asymptotic lower value is expressed by the positive part
of its deficit. A one-sided upper pair error correspondingly uses
only the positive excess. No additional two-sided pair convergence
is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics

namespace LambertDigits.Probability

theorem little_o_via_cell_count {J : ℕ → ℕ} {u : ℕ → ℝ}
    (hJ : ∀ n, 0 < J n) (hu : u =o[atTop] (fun n => (J n : ℝ))) :
    Tendsto (fun n => u n / J n) atTop (𝓝 0) := by
  apply (isLittleO_iff_tendsto (fun n hn => ?_)).mp hu
  exact False.elim ((ne_of_gt (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hn)

theorem little_o_positive_partial {J : ℕ → ℕ} {u : ℕ → ℝ}
    (hJ : ∀ n, 0 < J n)
    (hu : (fun n => max 0 (u n)) =o[atTop] (fun n => (J n : ℝ))) :
    Tendsto (fun n => max 0 (u n / J n)) atTop (𝓝 0) := by
  have ht := little_o_via_cell_count hJ hu
  convert ht using 1
  funext n
  simpa only [zero_div] using max_div_div_right (Nat.cast_nonneg (J n) : (0 : ℝ) ≤ J n) 0 (u n)

section Arrays

variable {S : ℕ → Type*} [∀ n, Fintype (S n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, ReadField (S n) (J n) (k n))
  {m : ∀ n, S n → Fin (k n) → ℕ}
  (G : ∀ n, Geometry (F n) (I n) (c n) (mStar n) (m n))
  (hJ : ∀ n, 0 < J n)

include G hJ

/-- Theorem, the variable collision lower bound Qλ−o(J)≤P₂.
-/
theorem array_variable_collision_little_o (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).Kbar) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).S2) =o[atTop] (fun n => (J n : ℝ)))
    (hfirst : (fun n => (F n).Flambda (lam n) - (F n).Qlambda (lam n))
      =o[atTop] (fun n => (J n : ℝ))) :
    (fun n => max 0 ((F n).Qlambda (lam n) - (F n).P2))
      =o[atTop] (fun n => (J n : ℝ)) := by
  have ht := array_variable_collision F G hJ lam L hlam0 hlamL hI
    (little_o_via_cell_count hJ hK) (little_o_via_cell_count hJ hS2)
    (little_o_via_cell_count hJ hfirst)
  apply (isLittleO_iff_tendsto (fun n hn => False.elim
    ((ne_of_gt (Nat.cast_pos.mpr (hJ n) : (0 : ℝ) < J n)) hn))).mpr
  convert ht using 1
  funext n
  have he := max_div_div_right (Nat.cast_nonneg (J n) : (0 : ℝ) ≤ J n) 0
    ((F n).Qlambda (lam n) - (F n).P2)
  simpa only [zero_div] using he.symm

/-- Theorem, the collision lower bound at the actual mean intensity.
-/
theorem array_mean_collision_little_o
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).Kbar) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).S2) =o[atTop] (fun n => (J n : ℝ))) :
    Tendsto (fun n => max 0 ((F n).b ^ 2 - (F n).P2 / J n)) atTop (𝓝 0) :=
  array_mean_collision F G hJ hI (little_o_via_cell_count hJ hK)
    (little_o_via_cell_count hJ hS2)

/-- Theorem, the compensator limit with the paper little-o contracts.
-/
theorem array_compensator_little_o (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).Kbar) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).S2) =o[atTop] (fun n => (J n : ℝ)))
    (hfirst : (fun n => (F n).Flambda (lam n) - (F n).Qlambda (lam n))
      =o[atTop] (fun n => (J n : ℝ)))
    (hpair : (fun n => max 0 ((F n).P2 - (F n).Qlambda (lam n)))
      =o[atTop] (fun n => (J n : ℝ))) :
    Tendsto (fun n => (F n).compensatorError (lam n)) atTop (𝓝 0) :=
  array_compensator_zero F G hJ lam L hlam0 hlamL hI
    (little_o_via_cell_count hJ hK) (little_o_via_cell_count hJ hS2)
    (little_o_via_cell_count hJ hfirst) (little_o_positive_partial hJ hpair)

/-- Theorem, the averaged conditional absolute error against the Poisson kernels.
-/
theorem array_window_little_o {r : ℕ} {kappa bw : ℝ}
    (W : ∀ n, WindowScheme (F n) r kappa bw) (hkappa : 0 < kappa) (hbw : 0 ≤ bw)
    (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : (fun n => (c n : ℝ) * (F n).Kbar) =o[atTop] (fun n => (J n : ℝ)))
    (hS2 : (fun n => (F n).S2) =o[atTop] (fun n => (J n : ℝ)))
    (hfirst : (fun n => (F n).Flambda (lam n) - (F n).Qlambda (lam n))
      =o[atTop] (fun n => (J n : ℝ)))
    (hpair : (fun n => max 0 ((F n).P2 - (F n).Qlambda (lam n)))
      =o[atTop] (fun n => (J n : ℝ))) (theta : Fin r → ℝ) :
    Tendsto (fun n => (F n).windowError (W n) (lam n) theta) atTop (𝓝 0) :=
  array_window_zero F G hJ W hkappa hbw lam L hlam0 hlamL hI
    (little_o_via_cell_count hJ hK) (little_o_via_cell_count hJ hS2)
    (little_o_via_cell_count hJ hfirst) (little_o_positive_partial hJ hpair) theta

end Arrays

#print axioms array_variable_collision_little_o
#print axioms array_mean_collision_little_o
#print axioms array_compensator_little_o
#print axioms array_window_little_o

end LambertDigits.Probability
