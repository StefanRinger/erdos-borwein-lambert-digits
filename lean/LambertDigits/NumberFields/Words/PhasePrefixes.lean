import LambertDigits.Binary.ExactPhasesNormalization
import LambertDigits.Foundations.Canonical.Binary.SequenceCircle
import LambertDigits.Resonance.Natural.PrefixProbability

/-! # The original phase law on uniform positive prefixes

The existing bounded complex mean adapter transfers every Fourier test.
Normalization retains the same positions and their exact reciprocal cardinality.
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Classical Topology NNReal BigOperators

namespace LambertDigits.NumberFields.Words
open LambertDigits.Digits.Laws LambertDigits.Binary

/-- Paper  thm:fields-binary. Positive positions in one fixed phase.
-/
def phasePrefixPositions (q ψ : ℕ) (X : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊X⌋₊).filter (fun m => m % q = ψ)

/-- Paper  thm:fields-binary. The original q/X-weighted prefix law.
-/
def phasePrefixEmpirical (B q ψ : ℕ) (α X : ℝ) : FiniteMeasure UnitAddCircle :=
  weightedCircleEmpirical B α (phasePrefixPositions q ψ X)
    (fun _ => Real.toNNReal ((q : ℝ) / X))

/-- Paper  thm:fields-binary. The literal uniform phase-prefix law.
-/
def exactPhasePrefixEmpirical (B q ψ : ℕ) (α X : ℝ) : FiniteMeasure UnitAddCircle :=
  weightedCircleEmpirical B α (phasePrefixPositions q ψ X)
    (fun _ => ((phasePrefixPositions q ψ X).card : ℝ≥0)⁻¹)

/-- Paper  thm:fields-binary. Finite Fourier identity on the same prefix.
-/
theorem circleFourier_phasePrefixEmpirical (B q ψ : ℕ) (α : ℝ)
    {X : ℝ} (hX : 0 < X) (k : ℤ) :
    circleFourier (phasePrefixEmpirical B q ψ α X) k =
      (q : ℂ) * cesaroMeanReal (fun m =>
        if m % q = ψ then phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α)) else 0) X := by
  have hI : Ioc 0 ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [phasePrefixEmpirical, circleFourier_weightedCircleEmpirical]
  simp only [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg q) hX.le),
    Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← mul_sum]
  unfold phasePrefixPositions cesaroMeanReal
  rw [hI, sum_filter]
  ring

/-- Paper  thm:fields-binary. All-scale phase laws have the same
weak limit on every positive prefix.
-/
theorem phasePrefixEmpirical_tendsto {B q ψ : ℕ} (hq : 0 < q)
    {α : ℝ} {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (phaseEmpirical B q ψ α) atTop (𝓝 ν)) :
    Tendsto (phasePrefixEmpirical B q ψ α) atTop (𝓝 ν) := by
  apply finiteMeasure_tendsto_of_circleFourier
  intro k
  let f : ℕ → ℂ := fun m =>
    if m % q = ψ then phaseChar ((k : ℝ) * ((B : ℝ) ^ m * α)) else 0
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    dsimp [f]
    split_ifs <;> simp
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : Tendsto (fun X => (q : ℂ) * scaleMean f X) atTop
      (𝓝 (circleFourier ν k)) := by
    apply (circleFourier_tendsto_of_weak h k).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [circleFourier_phaseEmpirical B q ψ α hX k,
      phaseFourierScaleMean_eq]
  have hd : Tendsto (scaleMean f) atTop (𝓝 (circleFourier ν k / (q : ℂ))) := by
    simpa only [mul_div_cancel_left₀ _ hqC] using hs.div_const (q : ℂ)
  have hp := (LambertDigits.Resonance.Natural.cesaroMeanReal_tendsto_of_scaleMean f hf hd).const_mul
    (q : ℂ)
  have hcancel : (q : ℂ) * (circleFourier ν k / (q : ℂ)) = circleFourier ν k := by
    field_simp
  rw [hcancel] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact (circleFourier_phasePrefixEmpirical B q ψ α hX k).symm

/-- Paper  thm:fields-binary. Every fixed valid phase occurs in all
sufficiently large positive prefixes.
-/
theorem phasePrefixPositions_card_pos {q ψ : ℕ} (hq : 0 < q) (hψ : ψ < q)
    {X : ℝ} (hX : 2 * (q : ℝ) ≤ X) :
    0 < (phasePrefixPositions q ψ X).card := by
  have hm : (q + ψ : ℝ) ≤ X := by
    have hψR : (ψ : ℝ) < q := by exact_mod_cast hψ
    linarith
  apply card_pos.mpr
  refine ⟨q + ψ, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩⟩
  · exact Nat.le_floor (by exact_mod_cast hm)
  · simp only [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hψ]

/-- Paper  thm:fields-binary. The total prefix mass before normalization.
-/
theorem phasePrefixEmpirical_mass (B q ψ : ℕ) (α X : ℝ) :
    (phasePrefixEmpirical B q ψ α X).mass =
      ((phasePrefixPositions q ψ X).card : ℝ≥0) * Real.toNNReal ((q : ℝ) / X) := by
  unfold FiniteMeasure.mass phasePrefixEmpirical
  rw [weightedCircleEmpirical_apply]
  simp only [Set.mem_univ, ite_true, sum_const, nsmul_eq_mul]

/-- Paper  thm:fields-binary. Normalizing the q/X law gives exactly
weight one over cardinality at every original sampled position.
-/
theorem normalize_phasePrefixEmpirical_eq (B : ℕ) {q ψ : ℕ} (hq : 0 < q)
    (α : ℝ) {X : ℝ} (hX : 0 < X)
    (hcard : 0 < (phasePrefixPositions q ψ X).card) :
    (phasePrefixEmpirical B q ψ α X).normalize.toFiniteMeasure =
      exactPhasePrefixEmpirical B q ψ α X := by
  have hn : phasePrefixEmpirical B q ψ α X ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [phasePrefixEmpirical_mass]
    apply mul_ne_zero
    · exact_mod_cast hcard.ne'
    · exact (Real.toNNReal_pos.mpr (div_pos (by exact_mod_cast hq) hX)).ne'
  rw [FiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero _ hn,
    phasePrefixEmpirical_mass]
  unfold phasePrefixEmpirical exactPhasePrefixEmpirical weightedCircleEmpirical
  rw [smul_sum]
  apply sum_congr rfl
  intro m hm
  rw [← smul_assoc]
  congr 1
  change (((phasePrefixPositions q ψ X).card : ℝ≥0) *
    Real.toNNReal ((q : ℝ) / X))⁻¹ * Real.toNNReal ((q : ℝ) / X) =
      ((phasePrefixPositions q ψ X).card : ℝ≥0)⁻¹
  have hw : Real.toNNReal ((q : ℝ) / X) ≠ 0 :=
    (Real.toNNReal_pos.mpr (div_pos (by exact_mod_cast hq) hX)).ne'
  rw [mul_inv_rev]
  field_simp

/-- Paper  thm:fields-binary. The actual uniform positive-prefix
samples converge to the original probability law.
-/
theorem exactPhasePrefixEmpirical_tendsto {B q ψ : ℕ}
    (hq : 0 < q) (hψ : ψ < q) {α : ℝ}
    {ν : ProbabilityMeasure UnitAddCircle}
    (h : Tendsto (phaseEmpirical B q ψ α) atTop (𝓝 ν.toFiniteMeasure)) :
    Tendsto (exactPhasePrefixEmpirical B q ψ α) atTop (𝓝 ν.toFiniteMeasure) := by
  have hp := phasePrefixEmpirical_tendsto hq h
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto hp ν.toFiniteMeasure_nonzero
  rw [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self] at hn
  have hf := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν |>.comp hn
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (2 * (q : ℝ))] with X hX
  exact normalize_phasePrefixEmpirical_eq B hq α
    (lt_of_lt_of_le (by positivity) hX) (phasePrefixPositions_card_pos hq hψ hX)

end LambertDigits.NumberFields.Words

#print axioms LambertDigits.NumberFields.Words.circleFourier_phasePrefixEmpirical
#print axioms LambertDigits.NumberFields.Words.phasePrefixEmpirical_tendsto
#print axioms LambertDigits.NumberFields.Words.phasePrefixPositions_card_pos
#print axioms LambertDigits.NumberFields.Words.phasePrefixEmpirical_mass
#print axioms LambertDigits.NumberFields.Words.normalize_phasePrefixEmpirical_eq
#print axioms LambertDigits.NumberFields.Words.exactPhasePrefixEmpirical_tendsto
