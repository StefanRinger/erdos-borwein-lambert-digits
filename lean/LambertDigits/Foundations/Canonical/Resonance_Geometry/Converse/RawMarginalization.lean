import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ConcretePivots
import LambertDigits.Resonance.Geometry.Converse.RowsAtoms

/-!
# Exact marginalization of the unbounded raw transcripts

The sum ranges over every actual raw fiber. The source remains the full
product Poisson source. No finite or truncated replacement source is used.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

section Marginalization
variable {Ω Ξ Γ β : Type*}

theorem weightedEventMass_fiberwise {p : Ω → ℝ} (hs : Summable p)
    (raw : Ω → Ξ) (E : Set Ω) :
    HasSum (fun η => weightedEventMass p {x | raw x = η ∧ x ∈ E})
      (weightedEventMass p E) := by
  have h := hasSum_weightedPushforward (hs.indicator E).hasSum raw
  convert h using 1
  · funext η
    unfold weightedPushforward weightedEventMass
    apply tsum_congr
    intro x
    by_cases hraw : raw x = η <;> by_cases hx : x ∈ E <;>
      simp [Set.indicator, hraw, hx]
  · rfl

/-- Marginalising the literal raw fiber keeps the exact coarse count and
its score. Empty and zero-mass raw fibers are included automatically. -/
theorem raw_fiber_marginal_le {p : Ω → ℝ} (hs : Summable p)
    (raw : Ω → Ξ) (code : Ω → β) (coarse : Ω → Γ)
    (hcoarse : ∀ x y, raw x = raw y → coarse x = coarse y)
    (cap : Γ → ℝ) (b : β)
    (hraw : ∀ x₀,
      weightedEventMass p {x | raw x = raw x₀ ∧ code x = b} ≤
        weightedEventMass p {x | raw x = raw x₀} * cap (coarse x₀))
    (e : Γ) :
    weightedEventMass p {x | code x = b ∧ coarse x = e} ≤
      weightedEventMass p {x | coarse x = e} * cap e := by
  have hl := weightedEventMass_fiberwise hs raw {x | code x = b ∧ coarse x = e}
  have hr := weightedEventMass_fiberwise hs raw {x | coarse x = e}
  rw [← hl.tsum_eq, ← hr.tsum_eq, ← tsum_mul_right]
  apply Summable.tsum_le_tsum _ hl.summable (hr.summable.mul_right (cap e))
  intro η
  by_cases hpoint : ∃ x₀, raw x₀ = η ∧ coarse x₀ = e
  · obtain ⟨x₀, hx₀, he₀⟩ := hpoint
    have hc : ∀ x, raw x = η → coarse x = e := by
      intro x hx
      exact (hcoarse x x₀ (hx.trans hx₀.symm)).trans he₀
    have hleft : {x | raw x = η ∧ x ∈ {x | code x = b ∧ coarse x = e}} =
        {x | raw x = raw x₀ ∧ code x = b} := by
      ext x
      simp only [Set.mem_setOf_eq, hx₀]
      constructor
      · rintro ⟨hx, hb, he⟩
        exact ⟨hx, hb⟩
      · rintro ⟨hx, hb⟩
        exact ⟨hx, hb, hc x hx⟩
    have hright : {x | raw x = η ∧ x ∈ {x | coarse x = e}} =
        {x | raw x = raw x₀} := by
      ext x
      simp only [Set.mem_setOf_eq, hx₀]
      exact ⟨And.left, fun hx => ⟨hx, hc x hx⟩⟩
    rw [hleft, hright, ← he₀]
    exact hraw x₀
  · have hleft : {x | raw x = η ∧ x ∈ {x | code x = b ∧ coarse x = e}} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hpoint ⟨x, hx.1, hx.2.2⟩
    have hright : {x | raw x = η ∧ x ∈ {x | coarse x = e}} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hpoint ⟨x, hx⟩
    rw [hleft, hright, weightedEventMass_empty, zero_mul]

end Marginalization

namespace ExponentialData
variable {a : ℕ} {d : LambertDigits.Resonance.ZeroBlocks.MStarData a} (C : ExponentialData d)

/-- Specialisation to the actual raw geometry and actual selected counts.
The remaining premise is exactly the already proved physical raw atom,
ready for the concrete selected chain. No coarsening invariance is assumed. -/
theorem actual_pivots_marginal_of_raw_atoms {B : ℕ} (hB : 0 < B)
    (Y s : ℕ) (w : C.Remainder Y s) (angle : ℝ) (vbar : ℤ)
    (L0 k : ℕ) (τ : ℝ) (word : JointWordAlphabet B (C.L Y) (C.D Y))
    (hraw : ∀ x₀ : C.Source Y,
      weightedEventMass (C.reference Y)
        {x | C.actualRawProtocol Y s w angle vbar L0 x =
          C.actualRawProtocol Y s w angle vbar L0 x₀ ∧ C.code hB Y s w x = word} ≤
        weightedEventMass (C.reference Y)
          {x | C.actualRawProtocol Y s w angle vbar L0 x =
            C.actualRawProtocol Y s w angle vbar L0 x₀} *
          Real.exp (-C.score Y (C.actualPivotCounts Y s w angle vbar L0 k τ x₀)))
    (e : C.PivotRecord Y) :
    weightedEventMass (C.reference Y)
      {x | C.code hB Y s w x = word ∧ C.actualPivotCounts Y s w angle vbar L0 k τ x = e} ≤
      weightedEventMass (C.reference Y)
        {x | C.actualPivotCounts Y s w angle vbar L0 k τ x = e} * Real.exp (-C.score Y e) := by
  exact raw_fiber_marginal_le (C.reference_hasSum Y).summable
    (C.actualRawProtocol Y s w angle vbar L0) (C.code hB Y s w)
    (C.actualPivotCounts Y s w angle vbar L0 k τ)
    (fun x y he => C.actualPivotCounts_eq_of_rawProtocol Y s w angle vbar L0 k τ he)
    (fun e => Real.exp (-C.score Y e)) word hraw e

#print axioms actual_pivots_marginal_of_raw_atoms

end ExponentialData
#print axioms raw_fiber_marginal_le
end
end LambertDigits.Resonance.Geometry.Converse
