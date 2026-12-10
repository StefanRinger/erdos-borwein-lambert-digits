import LambertDigits.Foundations.Analytic.RealAPDivisibility
import LambertDigits.Normality.Divergence.CeilingSource
import LambertDigits.Normality.Divergence.Pisot.RemainderSource

/-! The original equal residue-class mixture at a real scale N.
The source interval is exactly (N,2N], and each class keeps its own
actual cardinality. No natural-scale source is substituted. -/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Normality.Divergence
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:tail (Lemma F.5), the actual uniform class mixture
on the original real source, with the selected class retained. -/
def realResidueMixtureSample (N : ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) : Sample (Σ _s : Fin Q, ℕ) :=
  (Sample.uniformOn (univ : Finset (Fin Q)) ⟨⟨0, hQ⟩, mem_univ _⟩).mixture
    (fun s => realAPSample N Q s hQ hN)

/-- Paper: lem:tail (Lemma F.5), the exact support of the real mixture. -/
theorem realResidueMixtureMem {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (ω : Σ _s : Fin Q, ℕ) :
    ω ∈ (realResidueMixtureSample N Q hQ hN).s ↔ ω.2 ∈ probe N Q ω.1 := by
  simp only [realResidueMixtureSample, Sample.mixture, Sample.uniformOn,
    realAPSample, mem_sigma, mem_univ, true_and]

/-- Paper: lem:tail (Lemma F.5), both literal real endpoints and
the actual residue are preserved by the finite sample. -/
theorem realResidueMixtureBounds {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (ω : Σ _s : Fin Q, ℕ)
    (hω : ω ∈ (realResidueMixtureSample N Q hQ hN).s) :
    N < (ω.2 : ℝ) ∧ (ω.2 : ℝ) ≤ 2 * N ∧ Nat.ModEq Q ω.2 ω.1.val := by
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  obtain ⟨hn, hmod⟩ := mem_filter.mp ((realResidueMixtureMem hQ hN ω).mp hω)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  exact ⟨(Nat.floor_lt hN0).mp hlo,
    (by exact_mod_cast hhi : (ω.2 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity)), hmod⟩

/-- Paper: lem:tail (Lemma F.5), the genuine point weights of the
class mixture are at most twice the reciprocal real scale. -/
theorem realResidueMixtureWeightLe {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (ω : Σ _s : Fin Q, ℕ) :
    (realResidueMixtureSample N Q hQ hN).w ω ≤ 2 / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  change (1 / ((univ : Finset (Fin Q)).card : ℝ)) *
    (1 / ((probe N Q ω.1).card : ℝ)) ≤ _
  simp only [card_univ, Fintype.card_fin]
  calc
    _ ≤ (1 / (Q : ℝ)) * (2 * (Q : ℝ) / N) :=
      mul_le_mul_of_nonneg_left (realAPInvCardLe hQ hN ω.1) (by positivity)
    _ = _ := by field_simp

/-- Paper: lem:tail (Lemma F.5), the chosen class is uniquely
determined by the actual sampled integer. -/
theorem realResidueMixtureSecondInjOn {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) :
    Set.InjOn (fun ω : Σ _s : Fin Q, ℕ => ω.2)
      ((realResidueMixtureSample N Q hQ hN).s : Set (Σ _s : Fin Q, ℕ)) := by
  rintro ⟨s, n⟩ hs ⟨t, k⟩ ht hnk
  have hsmod := (realResidueMixtureBounds hQ hN ⟨s,n⟩ hs).2.2
  have htmod := (realResidueMixtureBounds hQ hN ⟨t,k⟩ ht).2.2
  change n = k at hnk
  change n % Q = s.val % Q at hsmod
  change k % Q = t.val % Q at htmod
  rw [Nat.mod_eq_of_lt s.isLt] at hsmod
  rw [Nat.mod_eq_of_lt t.isLt] at htmod
  have hst : s = t := Fin.ext (hsmod.symm.trans
    ((congrArg (fun z : ℕ => z % Q) hnk).trans htmod))
  subst t
  subst k
  rfl

/-- Paper: lem:tail (Lemma F.5), the original ceiling read is
positive and at most 2N on the same real source. -/
theorem realResidueCeilingBounds {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) {e : ℕ} (he : 0 < e)
    (ω : Σ _s : Fin Q, ℕ)
    (hω : ω ∈ (realResidueMixtureSample N Q hQ hN).s) :
    1 ≤ ceilIndex e ω.2 ∧ (ceilIndex e ω.2 : ℝ) ≤ 2 * N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hb := realResidueMixtureBounds hQ hN ω hω
  have hn : (0 : ℝ) < ω.2 := by linarith
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  exact ⟨Nat.one_le_ceil_iff.mpr (div_pos hn heR),
    (by exact_mod_cast ceilIndex_le_index he ω.2 :
      (ceilIndex e ω.2 : ℝ) ≤ ω.2).trans hb.2.1⟩

/-- Paper: lem:tail (Lemma F.5), each actual ceiling value has
at most e preimages in the original real mixture. -/
theorem realResidueCeilingFiberCardLe {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) {e : ℕ} (he : 0 < e) (k : ℕ) :
    ((realResidueMixtureSample N Q hQ hN).s.filter
      (fun ω => ceilIndex e ω.2 = k)).card ≤ e := by
  apply ceilIndex_fiber_card_le _ (fun ω : Σ _s : Fin Q, ℕ => ω.2)
    _ (realResidueMixtureSecondInjOn hQ hN) he k
  intro ω hω
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn := (realResidueMixtureBounds hQ hN ω hω).1
  have hnr : (0 : ℝ) < ω.2 := by linarith
  exact_mod_cast hnr

/-- Paper: lem:tail (Lemma F.5), exact expectation as the average
of the genuine real AP means, including class-dependent tests. -/
theorem realResidueMixtureExpectation {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (F : (Σ _s : Fin Q, ℕ) → ℝ) :
    (realResidueMixtureSample N Q hQ hN).expectation F =
      (∑ s : Fin Q, (∑ n ∈ probe N Q s, F ⟨s,n⟩) /
        (probe N Q s).card) / (Q : ℝ) := by
  rw [realResidueMixtureSample, Sample.mixture_expectation]
  simp only [Sample.uniformOn, card_univ, Fintype.card_fin,
    realAPSampleExpectation, ← mul_sum]
  ring

/-- Paper: lem:tail (Lemma F.5), the literal mean of the real
AP probabilities. This definition retains the true class denominators. -/
def realAverageAPBadProbability (N : ℝ) (Q : ℕ) (E : Fin Q → ℕ → Prop) : ℝ :=
  (∑ s : Fin Q, (((probe N Q s).filter (E s)).card : ℝ) /
    (probe N Q s).card) / (Q : ℝ)

/-- Paper: lem:tail (Lemma F.5), the actual AP event probability
equals its mass in the unchanged real residue mixture. -/
theorem realAverageAPBadProbabilityEqSourceMass {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (E : Fin Q → ℕ → Prop) :
    realAverageAPBadProbability N Q E =
      ∑ ω ∈ (realResidueMixtureSample N Q hQ hN).s.filter
        (fun ω => E ω.1 ω.2), (realResidueMixtureSample N Q hQ hN).w ω := by
  have he := realResidueMixtureExpectation hQ hN
    (fun ω => if E ω.1 ω.2 then (1 : ℝ) else 0)
  have hind : (∑ ω ∈ (realResidueMixtureSample N Q hQ hN).s.filter
      (fun ω => E ω.1 ω.2), (realResidueMixtureSample N Q hQ hN).w ω) =
      (realResidueMixtureSample N Q hQ hN).expectation
        (fun ω => if E ω.1 ω.2 then (1 : ℝ) else 0) := by
    simp only [Sample.expectation, sum_filter]
    apply sum_congr rfl
    intro ω _
    split_ifs <;> simp
  rw [hind, he]
  unfold realAverageAPBadProbability
  congr 1
  apply sum_congr rfl
  intro s _
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end LambertDigits.Foundations.Analytic
