import LambertDigits.Foundations.Canonical.Poisson_Hits.HitsPlus

/-!
# One coordinate of the plus hit-count law

The window convention begins at m+1. Both identities retain this shift
explicitly and identify the one-dimensional product-Poisson target with
the scalar characteristic function.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace LambertDigits.Poisson.Hits

@[simp] theorem test_plus_one (theta : ℝ) (m : ℕ) :
    testPlus 1 (fun _ => theta) m =
      LambertDigits.Digits.Laws.expI (theta * (LambertDigits.Arithmetic.Model.Hplus (m + 1) : ℝ)) := by
  simp [testPlus, hitPlus]

@[simp] theorem poisson_minus_one (theta : ℝ) :
    LambertDigits.Digits.Laws.poissonMinus 1 (fun _ => theta) =
      Complex.exp (LambertDigits.Digits.Laws.expI theta - 1) := by
  simp [LambertDigits.Digits.Laws.poissonMinus]

/-- The joint law contains the actual plus count at m+1.
The set of scales remains literally the same. -/
theorem hits_plus_one_step {Ys : Set ℝ} (h : hitsPlusOn Ys)
    (theta : ℝ) :
    Tendsto (LambertDigits.Digits.Laws.scaleMean (fun m =>
      LambertDigits.Digits.Laws.expI (theta * (LambertDigits.Arithmetic.Model.Hplus (m + 1) : ℝ))))
      (atTop ⊓ 𝓟 Ys) (𝓝 (Complex.exp (LambertDigits.Digits.Laws.expI theta - 1))) := by
  have htest : testPlus 1 (fun _ => theta) =
      (fun m => LambertDigits.Digits.Laws.expI (theta * (LambertDigits.Arithmetic.Model.Hplus (m + 1) : ℝ))) :=
    funext (test_plus_one theta)
  simpa only [htest, poisson_minus_one] using
    h 1 (by omega) (fun _ => theta)

#print axioms test_plus_one
#print axioms poisson_minus_one
#print axioms hits_plus_one_step

end LambertDigits.Poisson.Hits
