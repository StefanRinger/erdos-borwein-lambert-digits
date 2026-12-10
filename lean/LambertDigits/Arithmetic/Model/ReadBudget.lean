import LambertDigits.Arithmetic.Model.BudgetConnection
import LambertDigits.Arithmetic.Model.EntropyElementary

/-!
# The budget pays for a shift once

The density estimate concerns the support of reading, not the number
of word incidences. Remainder variables may still be coupled arbitrarily
with the entire independent model field.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

theorem expected_read_le {S : Type} [Fintype S] {k : ℕ}
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (read traeger : S → Fin k → Prop)
    (hsub : ∀ s i, read s i → traeger s i)
    (ρ : ℝ)
    (hdichte : ∀ i, (∑ s, π s * (if traeger s i then 1 else 0)) ≤ ρ) :
    (∑ s, π s * ((univ.filter (read s)).card : ℝ)) ≤ k * ρ := by
  have hcard (s : S) : ((univ.filter (read s)).card : ℝ) =
      ∑ i : Fin k, if read s i then 1 else 0 := by
    simp
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i : Fin k, ∑ s, π s * (if traeger s i then 1 else 0) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (hπ s)
      by_cases h : read s i
      · simp [h, hsub s i h]
      · simp only [h, if_false]
        split_ifs <;> norm_num
    _ ≤ ∑ _i : Fin k, ρ := sum_le_sum fun i _ => hdichte i
    _ = _ := by simp

/-- S-B and S-P, followed by the arithmetic support count.
Both core contracts remain visible theorem parameters. -/
theorem budget_le_read_density (hBudget : kernelContractBudget)
    (hProjektion : kernelContractProjection)
    {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (d : S → BudgetData k) (A : S → Fin k → ℕ → Finset (Fin J))
    (hbild : isListProjection F (fun s => (d s).X) (fun s => (d s).q) A)
    (hll : ∀ s x, (d s).X.mass x ≠ 0 → ∀ i, ((d s).q i).mass (x i) ≠ 0)
    (read traeger : S → Fin k → Prop)
    (hsub : ∀ s i, read s i → traeger s i)
    (w : ℕ)
    (htraeger : ∀ s i j, w < j → ((d s).W i).mass j = 0)
    (hnull : ∀ s i, ¬read s i → ∀ j,
      ((d s).W i).mass j = if j = 0 then 1 else 0)
    (ρ : ℝ)
    (hdichte : ∀ i, (∑ s, F.π s * (if traeger s i then 1 else 0)) ≤ ρ) :
    F.Kbar ≤ 2 * k * ρ * Real.log (w + 1) := by
  have hbudget := budget_to_list_projection hBudget hProjektion F d A hbild hll
  have hent := entropy_sum_le_read F.π F.π_nonneg
    (fun s i => (d s).W i) read w htraeger hnull
  have hread := expected_read_le F.π F.π_nonneg read traeger hsub ρ hdichte
  have hlog : 0 ≤ Real.log (w + 1) := Real.log_nonneg (by
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    linarith)
  calc
    F.Kbar ≤ 2 * ∑ s, F.π s * ∑ i, discreteEntropy ((d s).W i) := hbudget
    _ ≤ 2 * ((∑ s, F.π s * ((univ.filter (read s)).card : ℝ)) *
        Real.log (w + 1)) := mul_le_mul_of_nonneg_left hent (by norm_num)
    _ ≤ 2 * ((k * ρ) * Real.log (w + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hread hlog) (by norm_num)
    _ = _ := by ring

#print axioms budget_le_read_density

end LambertDigits.Arithmetic.Model
