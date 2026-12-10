import LambertDigits.Profiles.Adaptive.PositiveFiberTransport
import LambertDigits.Profiles.Adaptive.PositivePivotLists

/-! # Exact independent-row factorization with genuine interval concentration -/
noncomputable section
open Finset Real Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32).
Every independent row uses its actual profile image law; the existing
finite product factorization then multiplies the row bounds.
-/
theorem imageRowsAtomBound {D J : Type*} [Fintype D]
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 2 ≤ χ)
    (F : D → CentralImageFamily μ χ hμ hχ) (js : D → List ℕ)
    {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 ≤ R)
    {q θ gap : ℝ} {k L0 H0 ell : ℕ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hwidth : ∀ d j, j ∈ js d →
      ((F d).summand j).upper - ((F d).summand j).lower ≤ R * baseWeight B j)
    (hconcentration : ∀ d j, j ∈ js d →
      IntervalConcentration ((F d).summand j) (q * baseWeight B j) ((F d).summand j).cap)
    (hcap : ∀ d j, j ∈ js d → ((F d).summand j).cap = θ)
    (hnum : baseWeight B L0 + 2 * R * baseWeight B k < q)
    (hsize : 2 * R * baseWeight B H0 < gap) (hgap : 0 < gap)
    (a b : D → J → ℝ) (hlen : ∀ d c, b d c - a d c ≤ baseWeight B ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ) :
    (∑ z : ∀ d, centralListsValues μ χ (js d),
      if ∀ d, σ d + imageListSum (F d) (js d) (z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ χ js z else 0) ≤ θ ^ (∑ d, (js d).length) := by
  simp only [centralRowsMass]
  rw [finite_rows_event_factored
    (fun d z => centralListsMass μ χ (js d) z)
    (fun d z => σ d + imageListSum (F d) (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c))]
  have hrow (d : D) :
      (∑ z : centralListsValues μ χ (js d),
        if σ d + imageListSum (F d) (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c)
        then centralListsMass μ χ (js d) z else 0) ≤ θ ^ (js d).length := by
    have hid : (fun z : centralListsValues μ χ (js d) =>
        if σ d + imageListSum (F d) (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c)
        then centralListsMass μ χ (js d) z else 0) =
      (fun z => centralListsMass μ χ (js d) z *
        (if σ d + imageListSum (F d) (js d) z ∈ ⋃ c, Set.Icc (a d c) (b d c)
          then 1 else 0)) := by
      funext z
      split_ifs <;> simp
    rw [hid]
    calc
      _ = finiteSumEventMass ((js d).map (F d).summand)
          (fun x => if σ d + x ∈ ⋃ c, Set.Icc (a d c) (b d c) then 1 else 0) :=
        imageListExpectationEqualsConvolution (F d) (js d)
          (fun x => if σ d + x ∈ ⋃ c, Set.Icc (a d c) (b d c) then 1 else 0)
      _ ≤ _ := pivotListIntervalTower hB hR (F d).summand (js d)
        (hsep d) (hword d) (hmin d) (hwidth d) (hconcentration d) (hcap d)
        hnum hsize hgap (a d) (b d) (hlen d) (htarget d) (σ d)
  calc
    _ ≤ ∏ d, θ ^ (js d).length := by
      apply Finset.prod_le_prod₀
      · intro d _
        apply sum_nonneg
        intro z _
        split_ifs
        · exact central_lists_mass_nonneg hμ hχ (js d) z
        · exact le_rfl
      · intro d _
        exact hrow d
    _ = θ ^ (∑ d, (js d).length) := by rw [Finset.prod_pow_eq_pow_sum]

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.imageRowsAtomBound
