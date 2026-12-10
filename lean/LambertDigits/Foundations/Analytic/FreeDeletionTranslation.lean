import LambertDigits.Foundations.Analytic.FreeDeletionActualCost
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PositiveCostPeriodicity

/-! Translation covariance for arbitrary residue circuits and their costs. -/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, every free circuit on residue
equalities defines a translation-covariant residue event.
-/
theorem freeDeletionCircuitResidueCongr {h J M ninput : ℕ}
    (data : ProhibitedPrimeFamily h J M)
    (literal : Fin ninput → ↥(data.P ∪ data.Q) × ℤ) (c : AC0Circuit ninput)
    (bad : ℤ → Prop)
    (hbad : ∀ n, c.eval (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) =
      true ↔ bad n)
    (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    bad n ↔ bad m := by
  rw [← hbad n, ← hbad m]
  have he : (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) =
      (fun i => decide (((literal i).1.val : ℤ) ∣ m + (literal i).2)) := by
    funext i
    apply Bool.decide_congr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_add, hnm (literal i).1]
  rw [he]

/-- Paper: as:deletion, translating the complete free
positive cost preserves its product mean.
-/
theorem freeDeletionCostAverageTranslate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hS : S ⊆ data.P ∪ data.Q) (q : ℕ)
    (hq : q ∈ retainedPrimeDivisors data.Q) (bad : ℤ → Prop)
    (hbad : ∀ n m, (∀ p : ↥(data.P ∪ data.Q),
      (n : ZMod p.val) = (m : ZMod p.val)) → (bad n ↔ bad m)) (site : ℤ) :
    (data.residueLaw B hB).average (fun x => actualPaddingCoefficient q *
      positivePrimeWeight S (data.residueOrigin x + site) *
        if (q : ℤ) ∣ data.residueOrigin x + site ∧ bad (data.residueOrigin x + site)
          then 1 else 0) =
    (data.residueLaw B hB).average (fun x => actualPaddingCoefficient q *
      positivePrimeWeight S (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧ bad (data.residueOrigin x) then 1 else 0) := by
  let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S n *
    if (q : ℤ) ∣ n ∧ bad n then 1 else 0
  have hF (n m : ℤ)
      (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) : F n = F m := by
    have hw := positivePrimeWeight_residue_congr S n m (fun p hp => hnm ⟨p, hS hp⟩)
    have hd := squarefree_divisor_congr data.Q q
      (retainedPrimeDivisor_squarefree data.Q data.primeQ hq)
      (retainedPrimeDivisor_factors data.Q data.primeQ hq) n m
      (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
    simp only [F, hw, hd, hbad n m hnm]
  exact data.residue_average_translate hB F hF site

/-- Paper: as:deletion, the density of the free event is
unchanged by every integer translation.
-/
theorem freeDeletionProbabilityTranslate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (bad : ℤ → Prop)
    (hbad : ∀ n m, (∀ p : ↥(data.P ∪ data.Q),
      (n : ZMod p.val) = (m : ZMod p.val)) → (bad n ↔ bad m)) (site : ℤ) :
    (data.residueLaw B hB).probability (fun x => bad (data.residueOrigin x + site)) =
      (data.residueLaw B hB).probability (fun x => bad (data.residueOrigin x)) := by
  apply data.residue_average_translate hB (fun n => if bad n then 1 else 0)
  intro n m hnm
  simp only [hbad n m hnm]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionCircuitResidueCongr
#print axioms LambertDigits.Foundations.Analytic.freeDeletionCostAverageTranslate
#print axioms LambertDigits.Foundations.Analytic.freeDeletionProbabilityTranslate
