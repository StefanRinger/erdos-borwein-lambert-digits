import LambertDigits.Foundations.Analytic.ProgressionActualCost
import LambertDigits.Foundations.Analytic.FreeDeletionShiftedRow

/-! Translation covariance retains the free progression residue coordinate. -/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, equality of extended residues
includes equality at every original selected prime.
-/
theorem progressionResidueCongrPrime {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (ℓ : ℕ) (n m : ℤ)
    (hnm : ∀ i, (n : ZMod (progressionPrimeModuli data ℓ i)) =
      (m : ZMod (progressionPrimeModuli data ℓ i))) (p : ↥(data.P ∪ data.Q)) :
    (n : ZMod p.val) = (m : ZMod p.val) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin ↥(data.P ∪ data.Q)).symm.surjective p
  exact hnm i.succ

/-- Paper: as:deletion, arbitrary residue circuits,
including progression literals, are translation covariant.
-/
theorem progressionCircuitResidueCongr {h J M ninput : ℕ}
    (data : ProhibitedPrimeFamily h J M) (ℓ : ℕ)
    (literal : Fin ninput → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
    (c : AC0Circuit ninput) (bad : ℤ → Prop)
    (hbad : ∀ n, c.eval (fun i => decide ((progressionPrimeModuli data ℓ (literal i).1 : ℤ) ∣
      n+(literal i).2)) = true ↔ bad n)
    (n m : ℤ)
    (hnm : ∀ i, (n : ZMod (progressionPrimeModuli data ℓ i)) =
      (m : ZMod (progressionPrimeModuli data ℓ i))) : bad n ↔ bad m := by
  rw [← hbad n, ← hbad m]
  have he : (fun i => decide ((progressionPrimeModuli data ℓ (literal i).1 : ℤ) ∣ n+(literal i).2)) =
      (fun i => decide ((progressionPrimeModuli data ℓ (literal i).1 : ℤ) ∣ m+(literal i).2)) := by
    funext i
    apply Bool.decide_congr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_add, hnm (literal i).1]
  rw [he]

/-- Paper: as:deletion, the full positive cost and its
arbitrary progression-dependent event retain their product means under translation.
-/
theorem progressionCostAverageTranslate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p)
    (S : Finset ℕ) (hS : S ⊆ data.P ∪ data.Q) (q : ℕ)
    (hq : q ∈ retainedPrimeDivisors data.Q) (bad : ℤ → Prop)
    (hbad : ∀ n m, (∀ i, (n : ZMod (progressionPrimeModuli data ℓ i)) =
      (m : ZMod (progressionPrimeModuli data ℓ i))) → (bad n ↔ bad m)) (site : ℤ) :
    (progressionPrimeLaw data hB ℓ).average (fun x => actualPaddingCoefficient q *
      positivePrimeWeight S (progressionPrimeOrigin data ℓ hℓ x+site) *
        if (q : ℤ) ∣ progressionPrimeOrigin data ℓ hℓ x+site ∧
          bad (progressionPrimeOrigin data ℓ hℓ x+site) then 1 else 0) =
    (progressionPrimeLaw data hB ℓ).average (fun x => actualPaddingCoefficient q *
      positivePrimeWeight S (progressionPrimeOrigin data ℓ hℓ x) *
        if (q : ℤ) ∣ progressionPrimeOrigin data ℓ hℓ x ∧
          bad (progressionPrimeOrigin data ℓ hℓ x) then 1 else 0) := by
  let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S n *
    if (q : ℤ) ∣ n ∧ bad n then 1 else 0
  have hF (n m : ℤ)
      (hnm : ∀ i, (n : ZMod (progressionPrimeModuli data ℓ i)) =
        (m : ZMod (progressionPrimeModuli data ℓ i))) : F n = F m := by
    have hp := progressionResidueCongrPrime data ℓ n m hnm
    have hw := positivePrimeWeight_residue_congr S n m (fun p h => hp ⟨p,hS h⟩)
    have hd := squarefree_divisor_congr data.Q q
      (retainedPrimeDivisor_squarefree data.Q data.primeQ hq)
      (retainedPrimeDivisor_factors data.Q data.primeQ hq) n m
      (fun p h => hp ⟨p,mem_union_right _ h⟩)
    simp only [F, hw, hd, hbad n m hnm]
  exact progressionPrimeAverageTranslate data hB ℓ hℓ F hF site

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.progressionResidueCongrPrime
#print axioms LambertDigits.Foundations.Analytic.progressionCircuitResidueCongr
#print axioms LambertDigits.Foundations.Analytic.progressionCostAverageTranslate
