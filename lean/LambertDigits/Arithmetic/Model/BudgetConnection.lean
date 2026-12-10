import LambertDigits.Arithmetic.Model.Assumptions

/-!
# Budget and projection in the arithmetic transfer

S-B is applied to the remainder vector actually read. Only afterwards
is S-P applied to the target lists. Initial weights remain unchanged.
The supplied contracts are applied here, not established.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace LambertDigits.Arithmetic.Model

theorem budget_to_list_projection (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (d : S → BudgetData k) (A : S → Fin k → ℕ → Finset (Fin J))
    (hbild : isListProjection F (fun s => (d s).X) (fun s => (d s).q) A)
    (hll : ∀ s x, (d s).X.mass x ≠ 0 → ∀ i, ((d s).q i).mass (x i) ≠ 0) :
    F.Kbar ≤ 2 * ∑ s, F.π s * ∑ i, discreteEntropy ((d s).W i) := by
  have hb := fun s => hBudget k (d s)
  have hp := hProjektion F (fun s => (d s).X) (fun s => (d s).q) A
    hbild (fun s => (hb s).1) hll
  unfold ReadField.Kbar
  calc
    _ ≤ ∑ s, F.π s * (2 * ∑ i, discreteEntropy ((d s).W i)) := by
      apply sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left ((hp.1 s).trans (hb s).2) (F.π_nonneg s)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring

/-- At most one hypothetical scalar value can hit a fixed cell. Together
with S-P this transfers the scalar atom bound to the list reference. -/
theorem reference_hit_mass_le_atom (hProjektion : kernelContractProjection)
    {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (P : S → DiscreteDistribution (Fin k → ℕ))
    (q : S → Fin k → DiscreteDistribution ℕ)
    (A : S → Fin k → ℕ → Finset (Fin J))
    (hbild : isListProjection F P q A)
    (hsum : ∀ s, Summable (klSummand (P s).mass (productMass (q s))))
    (hll : ∀ s x, (P s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0)
    (hunique : ∀ s i a y y', a ∈ A s i y → a ∈ A s i y' → y = y')
    {eta : ℝ} (heta : 0 ≤ eta)
    (hatom : ∀ s i y, (q s i).mass y ≤ eta) :
    ∀ s i a, F.referenceHitMass s i a ≤ eta := by
  classical
  have hp := (hProjektion F P q A hbild hsum hll).2
  intro s i a
  rw [hp s i a]
  by_cases hex : ∃ y, a ∈ A s i y
  · obtain ⟨y0, hy0⟩ := hex
    have heq : (fun y => if a ∈ A s i y then (q s i).mass y else 0) =
        (fun y => if y = y0 then (q s i).mass y0 else 0) := by
      funext y
      by_cases hy : y = y0
      · subst y
        simp [hy0]
      · have hn : a ∉ A s i y := fun h => hy (hunique s i a y y0 h hy0)
        simp [hy, hn]
    rw [heq]
    simpa using hatom s i y0
  · have hn : ∀ y, a ∉ A s i y := by simpa using hex
    simpa [hn] using heta

#print axioms budget_to_list_projection
#print axioms reference_hit_mass_le_atom

end LambertDigits.Arithmetic.Model
