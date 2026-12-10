import LambertDigits.Foundations.Analytic.FreeDeletionTranslation
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ShiftedRareComparison

/-! Separate endpoint shifts for every numerical pair, with a free circuit. -/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

def freeDeletionPositiveRow (D : Finset ℕ) (padding : ℕ → Finset ℕ)
    (bad : ℤ → Prop) (n : ℤ) : ℝ :=
  ∑ d ∈ D, ∑ q ∈ padding d, actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
    if (q : ℤ) ∣ n ∧ bad n then 1 else 0

/-- Paper: as:deletion, the cost is sampled with arbitrary
pair-dependent translations before the product-model row enlargement.
-/
theorem freeDeletionShiftedRowSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B ninput : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (literal : Fin ninput → ↥(data.P ∪ data.Q) × ℤ)
        (c : AC0Circuit ninput), c.depth ≤ 6 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c.eval (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) =
        true ↔ bad n) →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |(∑ d ∈ D, ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
          actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a + x.val : ℤ) + site d q) *
            if (q : ℤ) ∣ (a + x.val : ℤ) + site d q ∧
              bad ((a + x.val : ℤ) + site d q) then 1 else 0)) -
        (data.residueLaw B hB).average (fun x =>
          freeDeletionPositiveRow D padding bad (data.residueOrigin x))| ≤
            (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := freeDeletionActualCostSampling
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B ninput data hB hpool hBL literal c hc hsize bad hbad
    D hD hcard padding hpadding hqdegree site a N hN
  let μ := data.residueLaw B hB
  let atom := fun d q n => actualPaddingCoefficient q * positivePrimeWeight (Nat.primeFactors d) n *
    if (q : ℤ) ∣ n ∧ bad n then 1 else 0
  have hcongr := freeDeletionCircuitResidueCongr data literal c bad hbad
  have hpoint (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ padding d) :
      |uniformAverage (fun x : Fin N => atom d q ((a + x.val : ℤ) + site d q)) -
        μ.average (fun x => atom d q (data.residueOrigin x))| ≤ Real.exp (-(L ^ 9)) := by
    have hx := hb h J M B ninput data hB hpool hBL literal c hc hsize bad hbad
      d.primeFactors (hD d hd) (hcard d hd) q (hpadding d hd hq) (hqdegree d hd q hq)
      (site d q) a N hN
    dsimp only at hx
    rw [freeDeletionCostAverageTranslate data hB d.primeFactors (hD d hd) q
      (hpadding d hd hq) bad hcongr (site d q)] at hx
    exact hx
  have hinner (d : ℕ) (hd : d ∈ D) :
      |(∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
          atom d q ((a + x.val : ℤ) + site d q))) -
        μ.average (fun x => ∑ q ∈ padding d, atom d q (data.residueOrigin x))| ≤
          (padding d).card * Real.exp (-(L ^ 9)) := by
    rw [μ.average_finset_sum]
    simpa only [sum_const, nsmul_eq_mul] using finset_sum_error (padding d)
      (fun q => uniformAverage (fun x : Fin N => atom d q ((a + x.val : ℤ) + site d q)))
      (fun q => μ.average (fun x => atom d q (data.residueOrigin x)))
      (fun _ => Real.exp (-(L ^ 9))) (hpoint d hd)
  have hout := finset_sum_error D
    (fun d => ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
      atom d q ((a + x.val : ℤ) + site d q)))
    (fun d => μ.average (fun x => ∑ q ∈ padding d, atom d q (data.residueOrigin x)))
    (fun d => (padding d).card * Real.exp (-(L ^ 9))) hinner
  rw [← μ.average_finset_sum, ← sum_mul, ← Nat.cast_sum] at hout
  exact hout

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.freeDeletionShiftedRowSampling
