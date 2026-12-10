import LambertDigits.MultiValue.Model.Exponential.RecordEntropy
import LambertDigits.MultiValue.Model.Support
import LambertDigits.Normality.Divergence.Exponential.APWindowMoments

/-! # Actual arithmetic-progression moments for the multivalue remainder

each outside class count is bounded by the count
outside the same window in the active union. The repeated-prime excess
is independent of the labels and is exactly the already proved excess.
-/

noncomputable section
open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical
namespace LambertDigits.MultiValue.Model.Exponential.APMoments
open RecordEntropy
open LambertDigits.Normality.Divergence.Exponential.APMoments
  (outsideMomentBound outsideMomentBound_pos)

variable {rank : ℕ} {a : Fin rank → ℕ}

/-- an omitted prime of one class is omitted from
the corresponding common interval for the active union.
-/
theorem outsideClass_subset_union (d : MultiValueData a)
    (D w : ℕ) (z : ℝ) (b : Fin rank) (n : ℕ) :
    paperOutsideClassPrimes d D (fun b => activePrimeWindow (d.P b) w z) b n ⊆
      LambertDigits.Normality.Divergence.Exponential.paperOutsideActivePrimes d.supportModel D
        (activePrimeWindow d.P₀ w z) n := by
  intro p hp
  obtain ⟨hpL, hpb, hnot⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨hpL, ⟨b, hpb⟩, ?_⟩
  intro hpW
  apply hnot
  have h := (mem_activePrimeWindow d.P₀ w p z).mp hpW
  exact (mem_activePrimeWindow (d.P b) w p z).mpr ⟨h.1, hpb, h.2.2⟩

/-- the exact AP expectation of each outside
component obeys the original union-window moment bound.
-/
theorem ap_outsideClass_expectation_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset w : ℕ) (z : ℝ) (b : Fin rank)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      ((paperRestRecord d D (fun b => activePrimeWindow (d.P b) w z)
        (n + offset)).outsideClassCount b : ℝ)) ≤ outsideMomentBound D w z N Q X := by
  apply le_trans _ (LambertDigits.Normality.Divergence.Exponential.APMoments.ap_paperOutside_expectation_le_windows
    d.supportModel hQ hN hmodulus s offset w z hX)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ ((apSample N Q s hQ hN).w_nonneg n hn)
  dsimp only [paperRestRecord, LambertDigits.Normality.Divergence.Exponential.paperRestRecord]
  exact_mod_cast card_le_card (outsideClass_subset_union d D w z b (n + offset))

/-- one entropy cost for each retained outside count.
-/
theorem ap_outsideClass_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset w : ℕ) (z : ℝ) (b : Fin rank)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D (fun b => activePrimeWindow (d.P b) w z)
        (n + offset)).outsideClassCount b) ≤ log (outsideMomentBound D w z N Q X + 1) + 1 :=
  (apSample N Q s hQ hN).H_nat_le_log_of_mean _ (outsideMomentBound_pos _ _ _ _ _ _)
    (ap_outsideClass_expectation_le d hQ hN hmodulus s offset w z b hX)

/-- the actual vector, including correlations between
classes, costs at most the sum of its marginal entropies.
-/
theorem ap_paperOutside_entropy_le_windows {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset w : ℕ) (z : ℝ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D (fun b => activePrimeWindow (d.P b) w z)
        (n + offset)).outsideClassCount) ≤
      rank * (log (outsideMomentBound D w z N Q X + 1) + 1) := by
  apply ((apSample N Q s hQ hN).H_fintype_pi_le_sum _).trans
  have h := sum_le_sum (s := univ) (fun b (_ : b ∈ (univ : Finset (Fin rank))) =>
    ap_outsideClass_entropy_le d hQ hN hmodulus s offset w z b hX)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using h

/-- adding class labels leaves the repeated excess
unchanged pointwise.
-/
theorem repeatedExcess_eq_supportModel (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) :
    excessWeight (paperRestRecord d D P n).repeatedLarge =
      LambertDigits.Resonance.Geometry.Converse.RemainderEntropy.excessWeight
        (LambertDigits.Normality.Divergence.Exponential.paperRestRecord d.supportModel D ∅ n).repeatedLarge := by
  rw [excessWeight_paperRestRecord,
    LambertDigits.Normality.Divergence.Exponential.RecordEntropy.excessWeight_paperRestRecord]
  rfl

/-- the first moment concerns the genuine record and
the original AP law, with no change of numerical local factors.
-/
theorem ap_paperRepeated_expectation_le_uniform {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (s offset : ℕ) (P : Fin rank → Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      (excessWeight (paperRestRecord d D P (n + offset)).repeatedLarge : ℝ)) ≤
      1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N := by
  simpa only [repeatedExcess_eq_supportModel] using
    LambertDigits.Normality.Divergence.Exponential.APMoments.ap_paperRepeated_expectation_le_uniform
      d.supportModel hQ hN hD hmodulus s offset ∅ hX

/-- the exact multivalue repeated-record entropy
with the coding constant 4 (rank + 1) K².
-/
theorem ap_paperRepeated_entropy_le {N Q D X : ℕ} (d : MultiValueData a)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hD : 0 < D)
    (hmodulus : ∀ p ∈ Q.factorization.support, p ≤ D)
    (hS : ∀ p ∈ d.S₀, p ≤ D) (s offset : ℕ) (P : Fin rank → Finset ℕ)
    (hX : ∀ n ∈ apClass N Q s, n + offset ≤ X) :
    let mu := 1 / (D : ℝ) + 4 * (Q : ℝ) * (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) / N
    (apSample N Q s hQ hN).H (fun n =>
      (paperRestRecord d D P (n + offset)).repeatedLarge) ≤
      natMeanEntropyBound mu + mu * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
  dsimp only
  apply entropy_mstar_repeated_le_mean (apSample N Q s hQ hN) d _
    (fun n _ x hx => paperRestRecord_repeated_ge_two d D P (n + offset) hx)
    (fun n _ x hx => paperRestRecord_repeated_value_le d D P (n + offset) hS hx)
  · have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    positivity
  · exact ap_paperRepeated_expectation_le_uniform d hQ hN hD hmodulus s offset P hX

end LambertDigits.MultiValue.Model.Exponential.APMoments
