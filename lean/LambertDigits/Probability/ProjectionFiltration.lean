import LambertDigits.Probability.EntropyProjection
import LambertDigits.Probability.WeightedDV

/-! # Coarsening of the finite prefix filtration

Lemma: after coordinatewise projection, conditional hit probabilities
are recomputed. Their square sum can only decrease. Equality of original and
new compensators is not asserted. The proof uses orthogonality of
conditional expectations.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

variable {α β : Type*} [Fintype α] [Fintype β] {k : ℕ}

/-- The path projection determined by fixed site maps. -/
def coordinates_image (f : Fin k → α → β) (x : Fin k → α) : Fin k → β :=
  fun i => f i (x i)

theorem equalTo.coordinates_image {n : ℕ} {x y : Fin k → α}
    (h : equalTo n x y) (f : Fin k → α → β) :
    equalTo n (coordinates_image f x) (coordinates_image f y) := by
  intro i hi
  exact congrArg (f i) (h i hi)

theorem predictable.coordinates_image {n : ℕ} {g : (Fin k → β) → ℝ}
    (hg : predictable n g) (f : Fin k → α → β) :
    predictable n (fun x => g (coordinates_image f x)) := by
  intro x y h
  exact hg _ _ (h.coordinates_image f)

/-- The coarse conditional expectation has no larger second norm than the fine one. -/
theorem projection_conditional_square_le {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (f : Fin k → α → β) (n : ℕ)
    (h : (Fin k → β) → ℝ) :
    expectation (imageWeight P (coordinates_image f))
      (fun y => (conditionalExpectation (imageWeight P (coordinates_image f)) n h y) ^ 2) ≤
    expectation P (fun x => (conditionalExpectation P n (fun z => h (coordinates_image f z)) x) ^ 2) := by
  let R := imageWeight P (coordinates_image f)
  let u := conditionalExpectation P n (fun z => h (coordinates_image f z))
  let v := conditionalExpectation R n h
  have hR : ∀ y, 0 ≤ R y := image_weight_nonneg hP _
  have hv : predictable n v := conditional_expectation_constant R n h
  have ht := conditional_expectation_test hP n (fun z => h (coordinates_image f z))
    (fun x => v (coordinates_image f x)) (hv.coordinates_image f)
  have hr := conditional_expectation_test hR n h v hv
  have hcross : expectation P (fun x => v (coordinates_image f x) * u x) =
      expectation R (fun y => v y ^ 2) := by
    calc
      _ = expectation P (fun x => v (coordinates_image f x) * h (coordinates_image f x)) := ht
      _ = expectation R (fun y => v y * h y) := (image_weight_expectation P (coordinates_image f) (fun y => v y * h y)).symm
      _ = expectation R (fun y => v y * v y) := hr.symm
      _ = _ := by simp only [pow_two]
  have hsq := expectation_nonneg hP (fun x => sq_nonneg (u x - v (coordinates_image f x)))
  have he : expectation P (fun x => (u x - v (coordinates_image f x)) ^ 2) =
      expectation P (fun x => u x ^ 2) -
        2 * expectation P (fun x => v (coordinates_image f x) * u x) +
        expectation R (fun y => v y ^ 2) := by
    rw [image_weight_expectation]
    rw [← expectation_const_mul, ← expectation_sub, ← expectation_add]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he, hcross] at hsq
  change expectation R (fun y => v y ^ 2) ≤ expectation P (fun x => u x ^ 2)
  linarith

/-- Conditional hit squares of a field before projection to target lists. -/
def rawS2 {J : ℕ} (P : (Fin k → α) → ℝ)
    (A : Fin k → α → Finset (Fin J)) : ℝ :=
  ∑ a, ∑ i, expectation P (fun x =>
    (conditionalExpectation P i.val (fun y => if a ∈ A i (y i) then 1 else 0) x) ^ 2)

/-- The S₂ part of Lemma for finite alphabets.
-/
theorem projection_s2_le {J : ℕ} {P : (Fin k → α) → ℝ}
    (hP : ∀ x, 0 ≤ P x) (A : Fin k → α → Finset (Fin J)) :
    rawS2 (imageWeight P (coordinates_image A)) (fun _ z => z) ≤ rawS2 P A := by
  unfold rawS2
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro i _
  exact projection_conditional_square_le hP A i.val (fun y => if a ∈ y i then 1 else 0)

/-- The decrease of S₂ holds after every finite initial mixture. -/
theorem projection_s2_mean_le {S : Type*} [Fintype S] {J : ℕ}
    (pi : S → ℝ) (hpi : ∀ s, 0 ≤ pi s)
    (P : S → (Fin k → α) → ℝ) (hP : ∀ s x, 0 ≤ P s x)
    (A : S → Fin k → α → Finset (Fin J)) :
    (∑ s, pi s * rawS2 (imageWeight (P s) (coordinates_image (A s))) (fun _ z => z)) ≤
      ∑ s, pi s * rawS2 (P s) (A s) := by
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (projection_s2_le (hP s) (A s)) (hpi s)

/-- The quotient formulation used in projection is exactly the core S₂.
The different conventions on zero-mass prefixes carry no mass. -/
theorem ReadField.s2_at_eq_raw_s2 {S : Type*} [Fintype S] {J : ℕ}
    (F : ReadField S J k) (s : S) :
    F.s2At s = rawS2 (F.P s) (fun _ z => z) := by
  unfold ReadField.s2At rawS2
  apply Finset.sum_congr rfl
  intro a _
  rw [expectation_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : F.P s x = 0
  · simp [hx]
  · dsimp only
    rw [show conditionalExpectation (F.P s) i.val
        (fun y => if a ∈ y i then 1 else 0) x = F.p s i x a from
        F.conditional_expectation_hits s i a x hx]

#print axioms ReadField.s2_at_eq_raw_s2

#print axioms projection_conditional_square_le
#print axioms projection_s2_le

end LambertDigits.Probability
