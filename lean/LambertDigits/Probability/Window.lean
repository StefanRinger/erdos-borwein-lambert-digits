import LambertDigits.Probability.Antipinning

/-! Exact finite window and Poisson-kernel definitions for interface S-W. -/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- Complex expectation as a finite sum with original real weights. -/
def expectationC (s : S) (f : path J k → ℂ) : ℂ := ∑ x, (F.P s x : ℂ) * f x

/-- The joint characteristic function of an ordered cell window. -/
def windowChar {r : ℕ} (s : S) (W : Fin r → Fin J) (theta : Fin r → ℝ) : ℂ :=
  F.expectationC s (fun x => Complex.exp
    (Complex.I * (∑ j, (theta j : ℂ) * (N x (W j) : ℂ))))

/-- The product Poisson kernel with targets fixed in advance by s. -/
def poissonKernel (_F : ReadField S J k) {r : ℕ} (s : S) (W : Fin r → Fin J)
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) : ℂ :=
  Complex.exp (∑ j, (lam s (W j) : ℂ) * (Complex.exp (Complex.I * theta j) - 1))

/-- The modulus is taken before initial and window averaging. -/
def windowError {r : ℕ} {kappa bw : ℝ} (W : WindowScheme F r kappa bw)
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) : ℝ :=
  ∑ s, F.π s * ((∑ w ∈ W.window s,
    ‖F.windowChar s w theta - F.poissonKernel s w lam theta‖) / (W.window s).card)

end ReadField
end LambertDigits.Probability
