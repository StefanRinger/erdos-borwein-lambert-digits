import LambertDigits.Probability.AffineDistribution
import LambertDigits.Probability.ThinWindowBounds

/-! Counterexamples in the finite reading-field structures.
The declarations collect the constructions and finite source laws used
in the affine and thin-window counterexamples.
-/
noncomputable section
open Filter Finset LambertDigits.Probability Asymptotics
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: rem:inc-affine (Remark B.5), the actual affine source satisfies
all finite incidence, entropy, intensity and pair formulas, while its
conditional square sum has the stated exact size. -/
theorem affineCounterexampleFinite (q : ℕ) [Fact q.Prime] :
    Geometry (affineCountermodel q) (q*q) 1 q (fun _ _ => q) ∧
    (affineCountermodel q).Kbar = ((q : ℝ) - 2) * Real.log q ∧
    (affineCountermodel q).P2 = (q : ℝ) * ((q : ℝ) - 1) ∧
    (affineCountermodel q).P2 ≤ (q*q : ℕ) ∧
    (affineCountermodel q).S2 = 2 + (q : ℝ) * ((q : ℝ) - 2) ∧
    (affineCountermodel q).b = 1 ∧
    (∀ a : Fin (q*q), expectation ((affineCountermodel q).P ()) (fun y => N y a) = 1) ∧
    (∀ i : Fin q, ∀ a : Fin (q*q),
      (affineCountermodel q).referenceHits () i a = 1 / (q : ℝ)) := by
  refine ⟨affine_countermodel_geometry q, affine_countermodel_kbar q,
    affine_countermodel_p2 q, ?_, affine_countermodel_s2 q, affine_countermodel_b q,
    affine_countermodel_mean_one q, affine_countermodel_reference_hits q⟩
  rw [affine_countermodel_p2, Nat.cast_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

/-- Paper: rem:inc-affine (Remark B.5), exactly one dense row and one hit
in every other row, for every actual pair of affine coefficients. -/
theorem affineCounterexamplePath (q : ℕ) [Fact q.Prime]
    (ab : Fin q × Fin q) (d x : Fin q) :
    N (affinePath q (affineValues q ab)) (finProdFinEquiv (d, x)) =
      if d = ab.1 then (if x = ab.2 then (q : ℝ) else 0) else 1 :=
  affine_n_formula q ab d x

/-- Paper: rem:inc-affine (Remark B.5), the complete distribution of a
fixed cell, against every real test, with no asymptotic approximation. -/
theorem affineCounterexampleCellLaw (q : ℕ) [Fact q.Prime]
    (a : Fin (q*q)) (f : ℝ → ℝ) :
    expectation ((affineCountermodel q).P ()) (fun y => f (N y a)) =
      (((q : ℝ) - 1) / ((q : ℝ) * q)) * f 0 +
      (((q : ℝ) - 1) / q) * f 1 + (1 / ((q : ℝ) * q)) * f q :=
  affine_countermodel_counter_law q a f

/-- Paper: rem:inc-affine (Remark B.5), the entropy budget is small,
the separate square condition fails, and every predetermined cell
converges to one hit despite the Poisson pair upper bound. -/
theorem affineCounterexampleLimits :
    Tendsto affinePrimeCells atTop atTop ∧
    ((fun n => (affinePrimeArray n).Kbar) =o[atTop]
      (fun n => (affinePrimeCells n : ℝ))) ∧
    Tendsto (fun n => (affinePrimeArray n).S2 / (affinePrimeCells n : ℝ))
      atTop (𝓝 1) ∧
    Tendsto (fun n => (affinePrimeArray n).P2 / (affinePrimeCells n : ℝ))
      atTop (𝓝 1) ∧
    (∀ a : ∀ n, Fin (affinePrimeCells n),
      Tendsto (fun n => expectation ((affinePrimeArray n).P ())
        (fun y => if N y (a n) ≠ 1 then 1 else 0)) atTop (𝓝 0)) ∧
    ¬ Real.exp (-1) ≤ liminf (fun n => (affinePrimeArray n).empty) atTop :=
  ⟨affine_prime_cells_tendsto, affine_prime_array_budget_little_o,
    affine_prime_array_s2_one, affine_prime_array_pairs_one,
    affine_prime_array_concentration_one, affine_prime_array_refutes_void_without_s2⟩

/-- Paper: rem:inc-thin-windows (Remark B.6), the actual uniform
permutation source has the literal log-factorial entropy, its finite
bound, the exact square sum and pair count, and every cell has mean one. -/
theorem thinWindowCounterexampleFinite (q : ℕ) [Fact q.Prime] :
    Geometry (thinWindowField q) (q*q) 1 q (fun _ _ => q) ∧
    (thinWindowField q).Kbar = Real.log ((q : ℝ)^q / (q.factorial : ℝ)) ∧
    (thinWindowField q).Kbar ≤ (q : ℝ) ∧
    (thinWindowField q).S2 = (q : ℝ) * harmonicSum q ∧
    (thinWindowField q).P2 = (q : ℝ) * ((q : ℝ) - 1) ∧
    (thinWindowField q).P2 ≤ (q*q : ℕ) ∧
    (∀ a : Fin (q*q), expectation ((thinWindowField q).P ()) (fun y => N y a) = 1) := by
  refine ⟨thin_window_geometry q, ?_, ?_, thin_window_s2 q,
    thin_window_p2 q, thin_window_p2_le q, thin_window_mean_one q⟩
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    have hfact : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
    rw [thin_window_kbar, Real.log_div (pow_ne_zero _ hq) hfact, Real.log_pow]
  · rw [thin_window_kbar]
    exact permutationBudget_le q

/-- Paper: rem:inc-thin-windows (Remark B.6), the predetermined zero
row contains q cells, each certainly hit exactly once, and its actual
absolute characteristic-function error equals 1+exp(-2). -/
theorem thinWindowCounterexampleRow (q : ℕ) [Fact q.Prime] :
    ((thinWindowSchema q).window ()).card = q ∧
    (∀ a : Fin q, ∀ y : path (q*q) q, (thinWindowField q).P () y ≠ 0 →
      N y (finProdFinEquiv (affineZero q, a)) = 1) ∧
    (thinWindowField q).windowError (thinWindowSchema q)
      (fun _ _ => 1) (fun _ => Real.pi) = 1 + Real.exp (-2) :=
  ⟨thin_window_window_count q, thin_window_n_one q, thin_window_error_pi q⟩

/-- Paper: rem:inc-thin-windows (Remark B.6), both actual small budgets
hold and the pair target is correct, but the predetermined row has
vanishing density and its Fourier error does not tend to zero. -/
theorem thinWindowCounterexampleLimits :
    Tendsto (fun n => (thinWindowArray n).Kbar /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (thinWindowArray n).S2 /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (thinWindowArray n).P2 /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (((thinWindowArraySchema n).window ()).card : ℝ) /
      (countermodelPrime n * countermodelPrime n : ℕ)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => (thinWindowArray n).windowError (thinWindowArraySchema n)
      (fun _ _ => 1) (fun _ => Real.pi)) atTop (𝓝 0) :=
  ⟨thin_window_array_k_zero, thin_window_array_s2_zero,
    thin_window_array_p2_one, thin_window_array_density_zero,
    thin_window_array_error_non_zero⟩

end LambertDigits.Foundations.Analytic
