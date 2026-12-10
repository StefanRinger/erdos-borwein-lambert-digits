import LambertDigits.Foundations.Analytic.RealResidueMixture
import LambertDigits.Foundations.Analytic.GeometricTailsRealScale
import LambertDigits.Normality.Divergence.SourceMoment

/-! Genuine two-sided integer moments on the real residue mixture.
Positivity is imposed before toNat, so the discarded negative arguments
never create an artificial zero fiber. -/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Normality.Divergence
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:tail (Lemma F.5), restriction to positive shifted
indices preserves every original finite fiber bound. -/
theorem positiveIntegerShiftFiberCardLe {Ω : Type*} (s : Finset Ω)
    (m : Ω → ℕ) (e : ℕ)
    (hfiber : ∀ k : ℕ, (s.filter (fun ω => m ω = k)).card ≤ e)
    (j : ℤ) (k : ℕ) :
    ((s.filter (fun ω => 0 < (m ω : ℤ) + j)).filter
      (fun ω => ((m ω : ℤ) + j).toNat = k)).card ≤ e := by
  have hsub : (s.filter (fun ω => 0 < (m ω : ℤ) + j)).filter
      (fun ω => ((m ω : ℤ) + j).toNat = k) ⊆
      s.filter (fun ω => m ω = ((k : ℤ) - j).toNat) := by
    intro ω hω
    obtain ⟨hωpos, hk⟩ := mem_filter.mp hω
    obtain ⟨hω, hpos⟩ := mem_filter.mp hωpos
    have hcast : ((((m ω : ℤ) + j).toNat : ℕ) : ℤ) = (m ω : ℤ) + j :=
      Int.toNat_of_nonneg hpos.le
    exact mem_filter.mpr ⟨hω, by omega⟩
  exact (card_le_card hsub).trans (hfiber _)

/-- Paper: lem:tail (Lemma F.5), every positive argument of the
full real shift window lies in the actual prefix (0,4N]. -/
theorem realResiduePositiveShiftInPrefix {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) {e : ℕ} (he : 0 < e)
    (j : ℤ) (hj : |(j : ℝ)| ≤ N) (ω : Σ _s : Fin Q, ℕ)
    (hω : ω ∈ (realResidueMixtureSample N Q hQ hN).s)
    (hpos : 0 < (ceilIndex e ω.2 : ℤ) + j) :
    ((ceilIndex e ω.2 : ℤ) + j).toNat ∈ Ioc 0 ⌊4 * N⌋₊ := by
  have hm := realResidueCeilingBounds hQ hN he ω hω
  have hN0 : 0 ≤ N := (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ)).trans hN
  have hjle : (j : ℝ) ≤ N := (le_abs_self _).trans hj
  have hcastZ : ((((ceilIndex e ω.2 : ℤ) + j).toNat : ℕ) : ℤ) =
      (ceilIndex e ω.2 : ℤ) + j := Int.toNat_of_nonneg hpos.le
  have hcastR : ((((ceilIndex e ω.2 : ℤ) + j).toNat : ℕ) : ℝ) =
      (ceilIndex e ω.2 : ℝ) + (j : ℝ) := by exact_mod_cast hcastZ
  apply mem_Ioc.mpr
  refine ⟨by omega, Nat.le_floor ?_⟩
  linarith

/-- Paper: lem:tail (Lemma F.5), the literal zero extension reduces
the integer-shift moment to positive arguments of the same sample. -/
theorem realResidueIntegerMomentPositiveSum {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) (e : ℕ) (u : ℕ → ℝ)
    {η : ℝ} (hη : 0 < η) (j : ℤ) :
    (∑ ω ∈ (realResidueMixtureSample N Q hQ hN).s,
      (realResidueMixtureSample N Q hQ hN).w ω *
        |integerShiftCoefficient u (ceilIndex e ω.2) j| ^ η) =
    ∑ ω ∈ (realResidueMixtureSample N Q hQ hN).s.filter
      (fun ω => 0 < (ceilIndex e ω.2 : ℤ) + j),
      (realResidueMixtureSample N Q hQ hN).w ω *
        |u ((ceilIndex e ω.2 : ℤ) + j).toNat| ^ η := by
  rw [sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases hp : 0 < (ceilIndex e ω.2 : ℤ) + j
  · simp only [integerShiftCoefficient, if_pos hp]
  · simp only [integerShiftCoefficient, if_neg hp, abs_zero,
      Real.zero_rpow hη.ne', mul_zero]

/-- Paper: lem:tail (Lemma F.5), a real prefix moment controls all
integer shifts |j|≤N of the actual ceiling read. The source remains
the original real class mixture, with exponent eta unchanged. -/
theorem realResidueIntegerMomentOfPrefix {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) {e : ℕ} (he : 0 < e)
    (u : ℕ → ℝ) {η M : ℝ} (hη : 0 < η)
    (hprefix : (∑ n ∈ Ioc 0 ⌊4 * N⌋₊, |u n| ^ η) ≤ 4 * N * M) :
    integerLocalShiftMomentBound
      (Pisot.entropySampleInBits (realResidueMixtureSample N Q hQ hN))
      u (fun ω => ceilIndex e ω.2) η (8 * (e : ℝ) * M) N := by
  intro j hj
  let S := realResidueMixtureSample N Q hQ hN
  let s := S.s.filter (fun ω => 0 < (ceilIndex e ω.2 : ℤ) + j)
  let m := fun ω : Σ _s : Fin Q, ℕ => ((ceilIndex e ω.2 : ℤ) + j).toNat
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := by linarith
  have hm : ∀ ω ∈ s, m ω ∈ Ioc 0 ⌊4 * N⌋₊ := by
    intro ω hω
    exact realResiduePositiveShiftInPrefix hQ hN he j hj ω
      (mem_filter.mp hω).1 (mem_filter.mp hω).2
  have hfiber : ∀ k ∈ Ioc 0 ⌊4 * N⌋₊,
      (s.filter (fun ω => m ω = k)).card ≤ e := by
    intro k _
    exact positiveIntegerShiftFiberCardLe S.s (fun ω => ceilIndex e ω.2) e
      (fun k => realResidueCeilingFiberCardLe hQ hN he k) j k
  change (∑ ω ∈ S.s, S.w ω *
    |integerShiftCoefficient u (ceilIndex e ω.2) j| ^ η) ≤ _
  rw [realResidueIntegerMomentPositiveSum hQ hN e u hη j]
  calc
    _ ≤ (2 / N) * (e : ℝ) * ∑ k ∈ Ioc 0 ⌊4 * N⌋₊, |u k| ^ η :=
      weighted_sum_comp_le_of_fiberBound s _ S.w m _ e
        (by positivity) (fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
        (fun ω _ => realResidueMixtureWeightLe hQ hN ω) hm hfiber
    _ ≤ (2 / N) * (e : ℝ) * (4 * N * M) :=
      mul_le_mul_of_nonneg_left hprefix (by positivity)
    _ = _ := by field_simp; ring

/-- Paper: lem:tail (Lemma F.5), the existing active prefix mean
is consumed at the unchanged real source. The constant precedes every
modulus, real scale, row and signed shift. -/
theorem realActiveResidueIntegerMomentBound {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
      (hN : 2 * (Q : ℝ) ≤ N) {e : ℕ}, 0 < e →
      integerLocalShiftMomentBound
        (Pisot.entropySampleInBits (realResidueMixtureSample N Q hQ hN))
        (fun k => (u k : ℝ)) (fun ω => ceilIndex e ω.2) d.tailExponent
        (C * (e : ℝ) * Real.exp (activeMass d.P₀ (4 * N) / 2)) N := by
  obtain ⟨C, hC, hprefix⟩ := activeMeanBound_of_representation d hu
  refine ⟨8 * C, by positivity, ?_⟩
  intro N Q hQ hN e he
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h4N : 1 ≤ 4 * N := by linarith
  have hp := hprefix (4 * N) h4N
  have hh := realResidueIntegerMomentOfPrefix hQ hN he
    (fun k => (u k : ℝ)) d.tailExponent_pos
    (M := C * Real.exp (activeMass d.P₀ (4 * N) / 2))
    (by convert hp using 1 <;> ring)
  convert hh using 1 <;> ring

end LambertDigits.Foundations.Analytic
