import LambertDigits.Binary.Foundations
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Exact uniform normalization of the original phase samples

The paper samples each position in its original phase with equal probability.
The finite measures used in the Fourier interface have weight q/Y. This file
proves the adapter to reciprocal cardinality, on the same positions and the
same scale filter. The generic weak-continuity theorem for normalization is
Mathlib's `FiniteMeasure.tendsto_normalize_of_tendsto`.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical

namespace LambertDigits.Binary
open LambertDigits.Digits.Laws

/-- The literal reciprocal-cardinality empirical finite measure. -/
def exactPhaseEmpirical (B q ψ : ℕ) (α Y : ℝ) : FiniteMeasure UnitAddCircle :=
  weightedCircleEmpirical B α (phasePositions q ψ Y)
    (fun _ => ((phasePositions q ψ Y).card : ℝ≥0)⁻¹)

/-- An actual probability measure on every scale; on all large scales it is
exactly the uniform law of the given phase positions. -/
def uniformPhaseEmpirical (B q ψ : ℕ) (α Y : ℝ) : ProbabilityMeasure UnitAddCircle :=
  (phaseEmpirical B q ψ α Y).normalize

theorem phasePositions_card_pos {q ψ : ℕ} (hq : 0 < q) (hψ : ψ < q)
    {Y : ℝ} (hY : 2 * (q : ℝ) ≤ Y) : 0 < (phasePositions q ψ Y).card := by
  let N := ⌊Y⌋₊
  let m := q * (N / q + 1) + ψ
  have hdiv := Nat.mod_add_div N q
  have hmod := Nat.mod_lt N hq
  have hm : m = q * (N / q) + q + ψ := by simp only [m, Nat.mul_add, Nat.mul_one]
  have hNm : N < m := by omega
  have hmN : m ≤ N + 2 * q := by omega
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  have hmr : (m : ℝ) ≤ 2 * Y := by
    have hh : (m : ℝ) ≤ (N : ℝ) + 2 * q := by exact_mod_cast hmN
    have hN : (N : ℝ) ≤ Y := Nat.floor_le hY0
    linarith
  apply card_pos.mpr
  refine ⟨m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hNm, Nat.le_floor hmr⟩, ?_⟩⟩
  simp only [m, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hψ]

theorem phaseEmpirical_mass (B q ψ : ℕ) (α Y : ℝ) :
    (phaseEmpirical B q ψ α Y).mass =
      ((phasePositions q ψ Y).card : ℝ≥0) * Real.toNNReal ((q : ℝ) / Y) := by
  unfold FiniteMeasure.mass phaseEmpirical
  rw [weightedCircleEmpirical_apply]
  simp only [Set.mem_univ, ite_true, sum_const, nsmul_eq_mul]

theorem phaseEmpirical_ne_zero (B : ℕ) {q ψ : ℕ} (hq : 0 < q) (α : ℝ)
    {Y : ℝ} (hY : 0 < Y) (hcard : 0 < (phasePositions q ψ Y).card) :
    phaseEmpirical B q ψ α Y ≠ 0 := by
  apply (FiniteMeasure.mass_nonzero_iff _).mp
  rw [phaseEmpirical_mass]
  apply mul_ne_zero
  · exact_mod_cast hcard.ne'
  · exact (Real.toNNReal_pos.mpr (div_pos (by exact_mod_cast hq) hY)).ne'

/-- Every sampled position has exactly the weight 1/card; no asymptotic
normalization or change of the sample set remains in this identity. -/
theorem uniformPhaseEmpirical_eq (B : ℕ) {q ψ : ℕ} (hq : 0 < q) (α : ℝ)
    {Y : ℝ} (hY : 0 < Y) (hcard : 0 < (phasePositions q ψ Y).card) :
    (uniformPhaseEmpirical B q ψ α Y).toFiniteMeasure = exactPhaseEmpirical B q ψ α Y := by
  rw [uniformPhaseEmpirical, FiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero
    (phaseEmpirical B q ψ α Y) (phaseEmpirical_ne_zero B hq α hY hcard)]
  rw [phaseEmpirical_mass]
  unfold phaseEmpirical exactPhaseEmpirical weightedCircleEmpirical
  rw [smul_sum]
  apply sum_congr rfl
  intro m hm
  rw [← smul_assoc]
  congr 1
  change (((phasePositions q ψ Y).card : ℝ≥0) * Real.toNNReal ((q : ℝ) / Y))⁻¹ *
    Real.toNNReal ((q : ℝ) / Y) = ((phasePositions q ψ Y).card : ℝ≥0)⁻¹
  have hw : Real.toNNReal ((q : ℝ) / Y) ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos (by exact_mod_cast hq) hY)).ne'
  rw [mul_inv_rev]
  field_simp

theorem uniformPhaseEmpirical_eq_eventually (B : ℕ) {q ψ : ℕ}
    (hq : 0 < q) (hψ : ψ < q) (α : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      (uniformPhaseEmpirical B q ψ α Y).toFiniteMeasure = exactPhaseEmpirical B q ψ α Y := by
  filter_upwards [eventually_ge_atTop (2 * (q : ℝ))] with Y hY
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  exact uniformPhaseEmpirical_eq B hq α hY0 (phasePositions_card_pos hq hψ hY)

/-- Weak convergence of q/Y-normalized phase samples implies convergence
of the genuine uniform probability laws, on exactly the same filter. -/
theorem uniformPhaseEmpirical_tendsto {B q ψ : ℕ} {α : ℝ} {l : Filter ℝ}
    {ν : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (phaseEmpirical B q ψ α) l (𝓝 ν.toFiniteMeasure)) :
    Tendsto (uniformPhaseEmpirical B q ψ α) l (𝓝 ν) := by
  unfold uniformPhaseEmpirical
  rw [← ProbabilityMeasure.toFiniteMeasure_normalize_eq_self ν]
  exact FiniteMeasure.tendsto_normalize_of_tendsto h ν.toFiniteMeasure_nonzero

/-- The same limit written with the literal 1/card finite empirical measures. -/
theorem exactPhaseEmpirical_tendsto {B q ψ : ℕ} (hq : 0 < q) (hψ : ψ < q)
    {α : ℝ} {l : Filter ℝ} (hl : l ≤ atTop)
    {ν : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (phaseEmpirical B q ψ α) l (𝓝 ν.toFiniteMeasure)) :
    Tendsto (exactPhaseEmpirical B q ψ α) l (𝓝 ν.toFiniteMeasure) := by
  have hu := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν |>.comp
    (uniformPhaseEmpirical_tendsto h)
  exact hu.congr' ((uniformPhaseEmpirical_eq_eventually B hq hψ α).filter_mono hl)

/-- Literal probability-law version of the scale clause in Theorem.
-/
theorem general_uniform_scale_law {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hm : generalModelProperties (r := r) d) (hs : generalScaleLaw (r := r) d) :
    ∃ Ys : Set ℝ, LogFullScaleSet Ys ∧
      ∀ (ψ : ℕ) (hψ : ψ < phasePeriod r t),
        Tendsto (uniformPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
          (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) (atTop ⊓ 𝓟 Ys)
          (𝓝 (⟨proxyCircleMeasure (r := r) d ψ, (hm ψ hψ).1⟩ :
            ProbabilityMeasure UnitAddCircle)) := by
  obtain ⟨Ys, hYs, hlim⟩ := hs
  refine ⟨Ys, hYs, ?_⟩
  intro ψ hψ
  exact uniformPhaseEmpirical_tendsto (hlim ψ hψ)

/-- The statement can equally be expressed using the explicit sum of
Dirac masses with the reciprocal of the original phase cardinality. -/
theorem general_exact_scale_law {c r t : ℕ} (ht : 0 < t)
    (d : GeneralLocalData (c ^ t)) (hm : generalModelProperties (r := r) d)
    (hs : generalScaleLaw (r := r) d) :
    ∃ Ys : Set ℝ, LogFullScaleSet Ys ∧ ∀ ψ : ℕ, ψ < phasePeriod r t →
      Tendsto (exactPhaseEmpirical (c ^ r) (phasePeriod r t) ψ
        (LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.coeff)) (atTop ⊓ 𝓟 Ys)
        (𝓝 (proxyCircleLaw (r := r) d ψ)) := by
  obtain ⟨Ys, hYs, hlim⟩ := hs
  refine ⟨Ys, hYs, ?_⟩
  intro ψ hψ
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  let ν : ProbabilityMeasure UnitAddCircle := ⟨proxyCircleMeasure (r := r) d ψ, (hm ψ hψ).1⟩
  exact exactPhaseEmpirical_tendsto hq hψ inf_le_left (ν := ν) (hlim ψ hψ)

#print axioms phasePositions_card_pos
#print axioms uniformPhaseEmpirical_eq
#print axioms general_uniform_scale_law
#print axioms general_exact_scale_law

end LambertDigits.Binary
