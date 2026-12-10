import LambertDigits.Profiles.Adaptive.ArithmeticCoupling
import LambertDigits.Profiles.Adaptive.SampleEvents
import LambertDigits.Profiles.Adaptive.PoissonDeviation
import LambertDigits.Profiles.Adaptive.PositiveFibers

/-! # Event transfer on every adaptive arithmetic progression

The dependent arithmetic remainder is never replaced by an independent one.
Only the counter coordinate is transferred across the actual vector coupling.
-/

noncomputable section
open Finset Real
open scoped Classical BigOperators

namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), the actual AP source marginal.
-/
theorem ArithmeticCoupling.sourceLaw {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hS : (probe N Q a).Nonempty) :
    C.law.image Prod.fst = DiscreteDistribution.uniformFinsetLaw (probe N Q a) hS := by
  apply DiscreteDistribution.ext_mass
  intro n
  rw [C.source]
  simp only [DiscreteDistribution.uniform_finset_law_mass, uniformMass, one_div]

/-- Paper: prop:positive (Proposition F.32), event probabilities on
the true finite arithmetic source are exactly the first coupling marginal.
-/
theorem ArithmeticCoupling.sourceEvent {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hS : (probe N Q a).Nonempty) (E : ℕ → Prop) :
    C.law.eventMass (fun nz => E nz.1) =
      sampleEvent (Sample.uniformOn (probe N Q a) hS) E := by
  rw [← DiscreteDistribution.event_mass_image C.law Prod.fst E,
    C.sourceLaw hS, uniformLawEvent]

/-- Paper: prop:positive (Proposition F.32), every count coordinate
has its genuine Poisson marginal, uniformly in the source residue.
-/
theorem ArithmeticCoupling.coordinateLaw {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a) (j : Offset T) :
    C.law.image (fun nz => nz.2 j) = poissonDistribution (mean P) (mean_nonneg P) := by
  calc
    _ = (C.law.image Prod.snd).image (fun z => z j) := by
      rw [DiscreteDistribution.image_composition]
    _ = (poissonLaw T P).image (fun z => z j) := by rw [C.model]
    _ = _ := by
      simpa only [poissonLaw, DiscreteDistribution.product_law_nat_eq] using
        DiscreteDistribution.product_law_image_coordinate
          (fun _ : Offset T => poissonDistribution (mean P) (mean_nonneg P)) j

/-- Paper: prop:positive (Proposition F.32), any actual arithmetic
event covered by a single count event pays just the one vector discrepancy.
-/
theorem ArithmeticCoupling.counterEventTransfer {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hS : (probe N Q a).Nonempty) (j : Offset T)
    (E : ℕ → Prop) (A : ℕ → Prop)
    (hEA : ∀ n, E n → A (count T P n j)) :
    sampleEvent (Sample.uniformOn (probe N Q a) hS) E ≤
      4 / ξ^4 + (poissonDistribution (mean P) (mean_nonneg P)).eventMass A := by
  rw [← C.sourceEvent hS E]
  calc
    _ ≤ C.law.eventMass (fun nz => count T P nz.1 ≠ nz.2 ∨ A (nz.2 j)) := by
      apply C.law.event_mass_mono
      intro nz hE
      by_cases he : count T P nz.1 = nz.2
      · exact Or.inr (he ▸ hEA nz.1 hE)
      · exact Or.inl he
    _ ≤ C.law.eventMass (fun nz => count T P nz.1 ≠ nz.2) +
        C.law.eventMass (fun nz => A (nz.2 j)) := C.law.event_mass_or_le _ _
    _ = C.law.eventMass (fun nz => count T P nz.1 ≠ nz.2) +
        (poissonDistribution (mean P) (mean_nonneg P)).eventMass A := by
      rw [← DiscreteDistribution.event_mass_image C.law (fun nz => nz.2 j) A,
        C.coordinateLaw j]
    _ ≤ _ := add_le_add C.error le_rfl

/-- Paper: prop:positive (Proposition F.32), the actual count event
covered by finitely many possible jump positions has the Poisson atom cap.
-/
theorem ArithmeticCoupling.finiteCounterEvent {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hS : (probe N Q a).Nonempty) (j : Offset T)
    (E : ℕ → Prop) (A : Finset ℕ) (hmean : 1 ≤ mean P)
    (hEA : ∀ n, E n → count T P n j ∈ A) :
    sampleEvent (Sample.uniformOn (probe N Q a) hS) E ≤
      4 / ξ^4 + (A.card : ℝ) * (3 / sqrt (mean P)) := by
  apply (C.counterEventTransfer hS j E (fun k => k ∈ A) hEA).trans
  apply add_le_add le_rfl
  unfold DiscreteDistribution.eventMass
  rw [tsum_eq_sum (s := A) (fun k hk => by simp [hk])]
  calc
    _ = ∑ k ∈ A, LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (mean P) k := by
      apply sum_congr rfl
      intro k hk
      simp only [if_pos hk]
      rfl
    _ ≤ ∑ _k ∈ A, 3 / sqrt (mean P) :=
      sum_le_sum (fun k _ => poisson_atom_le_three_div_sqrt hmean k)
    _ = _ := by simp

/-- Paper: prop:positive (Proposition F.32), a tail of a single actual
count is bounded uniformly in every adaptive source progression.
-/
theorem ArithmeticCoupling.counterDeviation {N ξ : ℝ} {Q : ℕ} {T P : Finset ℕ}
    {a : Fin Q} (C : ArithmeticCoupling N ξ Q T P a)
    (hS : (probe N Q a).Nonempty) (j : Offset T)
    {d : ℝ} (hmean : 0 < mean P) (hd : 0 < d) (hdmean : d ≤ mean P) :
    sampleEvent (Sample.uniformOn (probe N Q a) hS)
      (fun n => d < |(count T P n j : ℝ)-mean P|) ≤
      4 / ξ^4 + 2 * exp (-(d^2 / (4*mean P))) := by
  apply (C.counterEventTransfer hS j
    (fun n => d < |(count T P n j : ℝ)-mean P|)
    (fun k => d ≤ |(k : ℝ)-mean P|) (fun _ h => h.le)).trans
  apply add_le_add le_rfl
  exact poissonAbsoluteDeviation hmean hd hdmean

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.ArithmeticCoupling.finiteCounterEvent
#print axioms LambertDigits.Profiles.Adaptive.ArithmeticCoupling.counterDeviation
