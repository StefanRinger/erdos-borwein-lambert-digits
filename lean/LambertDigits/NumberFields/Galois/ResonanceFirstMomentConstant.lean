import LambertDigits.Poisson.Hits.MomentsTauWeights
import LambertDigits.Probability.Coupling.FiniteContracts
import LambertDigits.Poisson.Hits.KernelAdapter

/-! # Exact first moments with a constant weight for each landing -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois

/-- For a marked field the target may depend on the output cell, but
its value on every actual landing can be a single constant. This turns
the weighted first moment into that constant times the unmarked mass. -/
theorem f_target_eq_const_hits {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (lam : S → Fin J → ℝ) (ρ : ℝ)
    (hland : ∀ s x, F.P s x ≠ 0 → ∀ i a, a ∈ x i → lam s a = ρ) :
    F.fTarget lam = ρ * ∑ s, F.π s * F.expectation s hitsSum := by
  have hp (s : S) (x : Fin k → Finset (Fin J)) (hx : F.P s x ≠ 0) :
      (∑ i, ∑ a ∈ x i, lam s a) = ρ * hitsSum x := by
    unfold hitsSum
    rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ _a ∈ x i, ρ := sum_congr rfl (fun a ha => hland s x hx i a ha)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hm (s : S) : F.expectation s (fun x => ∑ i, ∑ a ∈ x i, lam s a) =
      ρ * F.expectation s hitsSum := by
    unfold ReadField.expectation
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : F.P s x = 0
    · simp only [hx, zero_mul, mul_zero]
    · change F.P s x * (∑ i, ∑ a ∈ x i, lam s a) = _
      rw [hp s x hx]
      ring
  rw [← LambertDigits.Poisson.Hits.arith_to_kernel_flambda, LambertDigits.Poisson.Hits.flambda_eq_incidence_mean]
  change (∑ s, F.π s * F.expectation s (fun x => ∑ i, ∑ a ∈ x i, lam s a)) = _
  simp_rw [hm]
  rw [mul_sum]
  exact sum_congr rfl (fun s _ => by ring)

/-- The support condition can be checked on the deterministic alphabet. -/
theorem f_target_eq_const_hits_of_alphabet {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (lam : S → Fin J → ℝ) (ρ : ℝ)
    (hland : ∀ s i z, z ∈ F.admissible s i → ∀ a ∈ z, lam s a = ρ) :
    F.fTarget lam = ρ * ∑ s, F.π s * F.expectation s hitsSum :=
  f_target_eq_const_hits F lam ρ (fun s x hx i a ha => hland s i (x i) (F.pAdmissible s x hx i) a ha)

#print axioms f_target_eq_const_hits
#print axioms f_target_eq_const_hits_of_alphabet
end LambertDigits.NumberFields.Galois
