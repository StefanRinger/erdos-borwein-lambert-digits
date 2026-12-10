import LambertDigits.Foundations.Analytic.PaperProgressionModelRow

/-! The free rare row at integer origins on the literal paper supplies. -/
noncomputable section
open Finset Filter LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, sampling and the full rare-row
moment estimate combine without a prohibited-word assumption.
-/
theorem paperProgressionActualRow :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (W C : ℝ), 10 ≤ W → 0 ≤ C → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B ninput : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = paperCenteredPrimePool (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = truncatedPaddingSupply L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p),
      (ℓ : ℝ) ≤ Real.exp L →
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (literal : Fin ninput → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (c : AC0Circuit ninput), c.depth ≤ 6 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c.eval (fun i => decide ((progressionPrimeModuli data ℓ (literal i).1 : ℤ) ∣ n + (literal i).2)) =
        true ↔ bad n) →
      (progressionPrimeLaw data hB ℓ).probability (fun x => bad (progressionPrimeOrigin data ℓ hℓ x)) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * (∑ d ∈ D, ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
        actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a + x.val : ℤ) + site d q) *
          if (q : ℤ) ∣ (a + x.val : ℤ) + site d q ∧
            bad ((a + x.val : ℤ) + site d q) then 1 else 0)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) +
          T * (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hc⟩ := progressionShiftedRowSampling
  refine ⟨A, hA, ?_⟩
  intro W C hW hC
  filter_upwards [hc, paperProgressionModelRow W C hW hC, eventually_ge_atTop (1 : ℝ)]
    with L hc hm hL
  intro h M B ninput data hp hq hB ℓ _ hℓ hℓL hpool hBL literal c hcircuit hsize bad hbad
    hprob D hD padding hpadding hqdegree T hT hTcap site a N hN
  let J := primeSupplyCount W L
  let P := paperCenteredPrimeBands (L ^ (199 / 200 : ℝ)) W J
  have hprime := paperCenteredPrimeBands_prime (L ^ (199 / 200 : ℝ)) W J
  have hdisj := paperCenteredPrimeBands_disjoint (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (by linarith)
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisj (hD hd)
  have hsupport (d : ℕ) (hmem : d ∈ D) : d.primeFactors ⊆ data.P ∪ data.Q := by
    apply (hd d hmem).2.2.trans
    rw [hp]
    exact subset_union_left
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hj := primeSupplyCount_mul_bound W L (by linarith) hL
    have hlog : Real.log L ≤ L :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans (by linarith)
    have hn : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hj
    nlinarith [mul_nonneg hn (show 0 ≤ 6 * W - 1 by linarith), sq_nonneg (L - 1)]
  have hcard (d : ℕ) (hmem : d ∈ D) : (d.primeFactors.card : ℝ) ≤ L ^ 2 := by
    rw [(hd d hmem).2.1]
    exact hJ
  have hcompare := hc h J M B ninput data hB ℓ hℓ hℓL hpool hBL literal c hcircuit hsize bad hbad
    D hsupport hcard padding hpadding hqdegree site a N hN
  have hmodel := hm h M B data hp hq hB ℓ hℓ bad hprob D hD padding hpadding T hT hTcap
  have hdiff := (le_abs_self _).trans hcompare
  have hdiffT := mul_le_mul_of_nonneg_left hdiff hT
  nlinarith

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.paperProgressionActualRow
