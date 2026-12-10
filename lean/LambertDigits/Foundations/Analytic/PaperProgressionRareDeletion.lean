import LambertDigits.Foundations.Analytic.PaperProgressionActualRow

/-! Sum the free rare deletion over the actual numerical bins and endpoints. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the complete rare part with one
arbitrary supplied circuit per bin and arbitrary endpoint translations.
-/
theorem paperProgressionRareDeletion :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W C : ℝ), 10 ≤ W → 0 ≤ C → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p),
      (ℓ : ℝ) ≤ Real.exp L →
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (bins : Finset ℤ), (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      ∀ (ninput : ℤ → ℕ) (literal : ∀ j, Fin (ninput j) → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (c : ∀ j, AC0Circuit (ninput j)),
      (∀ j ∈ bins, (c j).depth ≤ 6 ∧ ((c j).size : ℝ) ≤ Real.exp (L ^ 3)) →
      ∀ (bad : ℤ → ℤ → Prop),
      (∀ j ∈ bins, ∀ n, (c j).eval
        (fun i => decide ((progressionPrimeModuli data ℓ (literal j i).1 : ℤ) ∣ n + (literal j i).2)) =
          true ↔ bad j n) →
      (∀ j ∈ bins, (progressionPrimeLaw data hB ℓ).probability
        (fun x => bad j (progressionPrimeOrigin data ℓ hℓ x)) ≤
          Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ))) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (R : Finset ℕ), R ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ R, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a : ℤ → ℤ) (N : ℤ → ℕ),
      (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
        actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
          if (q : ℤ) ∣ (a j + x.val : ℤ) + site j d q ∧
            bad j ((a j + x.val : ℤ) + site j d q) then 1 else 0)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) +
          bins.card * D.card * R.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := paperProgressionActualRow
  refine ⟨A, hA, ?_⟩
  intro W C hW hC
  filter_upwards [hb W C hW hC] with L hb
  intro h M B data hp hq hB ℓ _ hℓ hℓL hpool hBL bins hbins ninput literal c hc bad hbad
    hprob D hD R hR hdegree site a N hN
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  let T : ℝ := bins.card
  let cost := fun j : ℤ => ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
      if (q : ℤ) ∣ (a j + x.val : ℤ) + site j d q ∧
        bad j ((a j + x.val : ℤ) + site j d q) then 1 else 0)
  have hT : 0 < T := by
    dsimp only [T]
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have heach (j : ℤ) (hj : j ∈ bins) : T * cost j ≤
      Real.exp (-L ^ (9 / 10 : ℝ)) + T * D.card * R.card * Real.exp (-(L ^ 9)) := by
    have hh := hb h M B (ninput j) data hp hq hB ℓ hℓ hℓL hpool hBL (literal j) (c j)
      (hc j hj).1 (hc j hj).2 (bad j) (hbad j hj) (hprob j hj) D hD
      (fun _ => R) (fun _ _ => hR) (fun _ _ => hdegree) T hT.le hbins
      (site j) (a j) (N j) (hN j hj)
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id, mul_assoc, cost] using hh
  have hsum : T * (∑ j ∈ bins, cost j) ≤
      T * (Real.exp (-L ^ (9 / 10 : ℝ)) + T * D.card * R.card * Real.exp (-(L ^ 9))) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, (Real.exp (-L ^ (9 / 10 : ℝ)) +
          T * D.card * R.card * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  exact le_of_mul_le_mul_left hsum hT

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperProgressionRareDeletion
