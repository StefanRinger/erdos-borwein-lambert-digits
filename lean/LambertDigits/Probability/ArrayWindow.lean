import LambertDigits.Probability.ArrayCollision
import LambertDigits.Probability.WindowInterface

/-!
# The limit of averaged conditional window characteristic functions

The modulus is taken before initial and window averaging. Convergence
concerns the Poisson kernels; weak convergence via a continuity theorem
is not additionally asserted here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Asymptotics

namespace LambertDigits.Probability
namespace ReadField

variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

theorem window_error_nonneg {r : ℕ} {kappa bw : ℝ}
    (W : WindowScheme F r kappa bw) (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) :
    0 ≤ F.windowError W lam theta := by
  unfold windowError
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (F.π_nonneg s)
  exact div_nonneg (Finset.sum_nonneg (fun w _ => norm_nonneg _)) (Nat.cast_nonneg _)

end ReadField

section Arrays

variable {S : ℕ → Type*} [∀ n, Fintype (S n)]
  {J k I c mStar : ℕ → ℕ}
  (F : ∀ n, ReadField (S n) (J n) (k n))
  {m : ∀ n, S n → Fin (k n) → ℕ}
  (G : ∀ n, Geometry (F n) (I n) (c n) (mStar n) (m n))
  (hJ : ∀ n, 0 < J n)

include G hJ

/-- The finite bound is uniform in the Fourier parameters: even an arbitrary
deterministic parameter sequence may depend on the array index. -/
theorem array_window_theta_sequence_zero {r : ℕ} {kappa bw : ℝ}
    (W : ∀ n, WindowScheme (F n) r kappa bw) (hkappa : 0 < kappa) (hbw : 0 ≤ bw)
    (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).P2 - (F n).Qlambda (lam n)) / J n))
      atTop (𝓝 0)) (theta : ℕ → Fin r → ℝ) :
    Tendsto (fun n => (F n).windowError (W n) (lam n) (theta n)) atTop (𝓝 0) := by
  have hr := array_rest_null F G hJ lam L hlam0 hlamL hI hK hS2 hfirst hpair
  have hs := (Real.continuous_sqrt.tendsto 0).comp hr
  simp only [Real.sqrt_zero] at hs
  have he := ((hr.add hs).add hS2).const_mul (windowConstant r L * (bw / kappa))
  simp only [add_zero, mul_zero] at he
  apply squeeze_zero (fun n => (F n).window_error_nonneg (W n) (lam n) (theta n)) _ he
  intro n
  exact (F n).window_error_le_remainder (G n) (hJ n) (W n) hkappa hbw (theta n) (lam n)
    (hlam0 n) (hlamL n) le_rfl

/-- The exact characteristic-function limit statement of Theorem for fixed Fourier parameters.
-/
theorem array_window_zero {r : ℕ} {kappa bw : ℝ}
    (W : ∀ n, WindowScheme (F n) r kappa bw) (hkappa : 0 < kappa) (hbw : 0 ≤ bw)
    (lam : ∀ n, S n → Fin (J n) → ℝ) (L : ℝ)
    (hlam0 : ∀ n s a, 0 ≤ lam n s a) (hlamL : ∀ n s a, lam n s a ≤ L)
    (hI : (fun n => (I n : ℝ)) =O[atTop] (fun n => (J n : ℝ)))
    (hK : Tendsto (fun n => (c n : ℝ) * (F n).Kbar / J n) atTop (𝓝 0))
    (hS2 : Tendsto (fun n => (F n).S2 / J n) atTop (𝓝 0))
    (hfirst : Tendsto (fun n => ((F n).Flambda (lam n) - (F n).Qlambda (lam n)) / J n)
      atTop (𝓝 0))
    (hpair : Tendsto (fun n => max 0 (((F n).P2 - (F n).Qlambda (lam n)) / J n))
      atTop (𝓝 0)) (theta : Fin r → ℝ) :
    Tendsto (fun n => (F n).windowError (W n) (lam n) theta) atTop (𝓝 0) :=
  array_window_theta_sequence_zero F G hJ W hkappa hbw lam L hlam0 hlamL hI hK hS2 hfirst hpair
    (fun _ => theta)

end Arrays

#print axioms array_window_theta_sequence_zero
#print axioms array_window_zero

end LambertDigits.Probability
