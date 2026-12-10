import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ConditionalEntropyContinuity
import LambertDigits.Foundations.Canonical.Foundations_Entropy.FiniteEntropy
import Mathlib.Analysis.Convex.Integral

/-! # Finite-array perturbation entropy, with a measurable outer parameter

The pointwise disagreement probability may range over the whole unit interval.
The smallness condition is imposed only after integration over the partition
parameter. All entropies here are the existing bit entropies.
-/

noncomputable section

open Finset Real Filter MeasureTheory
open scoped Classical Topology

namespace LambertDigits.Pisot.Transfer

/-- The actual disagreement mass of two observations on a finite sample. -/
def sampleMismatch {Ω α : Type*} (S : LambertDigits.Averages.Sample Ω)
    (X Y : Ω → α) : ℝ :=
  ∑ ω ∈ S.s, if X ω = Y ω then 0 else S.w ω

theorem sampleMismatch_nonneg {Ω α : Type*} (S : LambertDigits.Averages.Sample Ω)
    (X Y : Ω → α) : 0 ≤ sampleMismatch S X Y := by
  apply Finset.sum_nonneg
  intro ω hω
  split_ifs
  · exact le_rfl
  · exact S.w_nonneg ω hω

theorem sampleMismatch_le_one {Ω α : Type*} (S : LambertDigits.Averages.Sample Ω)
    (X Y : Ω → α) : sampleMismatch S X Y ≤ 1 := by
  calc
    sampleMismatch S X Y ≤ ∑ ω ∈ S.s, S.w ω := by
      apply Finset.sum_le_sum
      intro ω hω
      split_ifs
      · exact S.w_nonneg ω hω
      · exact le_rfl
    _ = 1 := S.sum_w

theorem sampleMismatch_comm {Ω α : Type*} (S : LambertDigits.Averages.Sample Ω)
    (X Y : Ω → α) : sampleMismatch S X Y = sampleMismatch S Y X := by
  simp only [sampleMismatch, eq_comm]

theorem measurable_sampleMismatch {Θ Ω α : Type*}
    [MeasurableSpace Θ] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (S : LambertDigits.Averages.Sample Ω) (X Y : Θ → Ω → α)
    (hX : ∀ ω, Measurable (fun θ => X θ ω))
    (hY : ∀ ω, Measurable (fun θ => Y θ ω)) :
    Measurable (fun θ => sampleMismatch S (X θ) (Y θ)) := by
  unfold sampleMismatch
  apply Finset.measurable_sum
  intro ω _
  exact Measurable.ite (measurableSet_eq_fun (hX ω) (hY ω))
    measurable_const measurable_const

/-- Fano's coordinate cost in bits. -/
def perturbationEntropyCost (alphabetSize : ℕ) (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2 + p * Real.logb 2 alphabetSize

theorem integrable_perturbationEntropyCost {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] (A : ℕ) (p : Θ → ℝ)
    (hp : Measurable p) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∀ θ, p θ ≤ 1) :
    Integrable (fun θ => perturbationEntropyCost A (p θ)) μ := by
  have hi := LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const μ p hp 1 hp0 hp1
  have hb := LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const μ
    (fun θ => Real.binEntropy (p θ)) (Real.binEntropy_continuous.measurable.comp hp)
    (Real.log 2) (fun θ => Real.binEntropy_nonneg (hp0 θ) (hp1 θ))
    (fun _ => Real.binEntropy_le_log_two)
  exact (hb.div_const _).add (hi.mul_const _)

/-- Jensen is applied before the small-error restriction. In particular,
`p θ ≤ 1/2` is deliberately absent. -/
theorem integral_perturbationEntropyCost_le {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (A : ℕ) (hA : 0 < A)
    (p : Θ → ℝ) (hp : Measurable p) (hp0 : ∀ θ, 0 ≤ p θ) (hp1 : ∀ θ, p θ ≤ 1)
    (ε : ℝ) (hε : (∫ θ, p θ ∂μ) ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (∫ θ, perturbationEntropyCost A (p θ) ∂μ) ≤ perturbationEntropyCost A ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hi := LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const μ p hp 1 hp0 hp1
  have hb := LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const μ
    (fun θ => Real.binEntropy (p θ)) (Real.binEntropy_continuous.measurable.comp hp)
    (Real.log 2) (fun θ => Real.binEntropy_nonneg (hp0 θ) (hp1 θ))
    (fun _ => Real.binEntropy_le_log_two)
  have hj := Real.strictConcave_binEntropy.concaveOn.le_map_integral
    Real.binEntropy_continuous.continuousOn isClosed_Icc
    (Filter.Eventually.of_forall (fun θ => ⟨hp0 θ, hp1 θ⟩)) hi hb
  have hm := LambertDigits.Averages.binEntropy_le_of_le (integral_nonneg hp0) hε hε1
  have hlogA : 0 ≤ Real.logb 2 A := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hA)) hlog.le
  unfold perturbationEntropyCost
  rw [integral_add (hb.div_const _) (hi.mul_const _), integral_div, integral_mul_const]
  exact add_le_add (div_le_div_of_nonneg_right (hj.trans hm) hlog.le)
    (mul_le_mul_of_nonneg_right hε hlogA)

/-- A zero error is reserved for agreement without adding a letter to the alphabet. -/
def finiteLetterError {α : Type*} [Fintype α] (x y : α) : ℕ :=
  ((Fintype.equivFin α x).val + Fintype.card α - (Fintype.equivFin α y).val) %
    Fintype.card α

theorem finiteLetterError_lt {α : Type*} [Fintype α] [Nonempty α] (x y : α) :
    finiteLetterError x y < Fintype.card α :=
  Nat.mod_lt _ Fintype.card_pos

theorem finiteLetterError_eq_zero_iff {α : Type*} [Fintype α] (x y : α) :
    finiteLetterError x y = 0 ↔ x = y := by
  rw [finiteLetterError, LambertDigits.Averages.errDigit_eq_zero_iff
    (Fintype.equivFin α x).isLt (Fintype.equivFin α y).isLt]
  constructor
  · intro h
    exact (Fintype.equivFin α).injective (Fin.ext h)
  · intro h
    exact congrArg (fun a => (Fintype.equivFin α a).val) h

theorem finiteLetterError_reconstruct {α : Type*} [Fintype α] (x y : α) :
    ((Fintype.equivFin α y).val + finiteLetterError x y) % Fintype.card α =
      (Fintype.equivFin α x).val :=
  LambertDigits.Averages.digit_recon (Fintype.equivFin α x).isLt
    (Fintype.equivFin α y).isLt.le

theorem eq_of_finiteLetterError_eq {α : Type*} [Fintype α] {x x' y y' : α}
    (hy : y = y') (he : finiteLetterError x y = finiteLetterError x' y') : x = x' := by
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  rw [← finiteLetterError_reconstruct x y, ← finiteLetterError_reconstruct x' y', he, hy]

/-- Exact pointwise array Fano bound, without a smallness assumption on any coordinate. -/
theorem conditionalEntropy_array_le {Ω κ α : Type*}
    [Fintype κ] [Fintype α] [Nonempty α]
    (S : LambertDigits.Averages.Sample Ω) (X Y : Ω → κ → α) :
    LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) X Y ≤
      ∑ k : κ,
        (Real.binEntropy (sampleMismatch S (fun ω => X ω k) (fun ω => Y ω k)) /
          Real.log 2 +
        sampleMismatch S (fun ω => X ω k) (fun ω => Y ω k) *
          Real.logb 2 (Fintype.card α)) := by
  let E : Ω → κ → ℕ := fun ω k => finiteLetterError (X ω k) (Y ω k)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdet : S.H (fun ω => (X ω, Y ω)) ≤ S.H (fun ω => (Y ω, E ω)) := by
    apply S.H_le_of_determined
    intro i hi j hj h
    apply Prod.ext
    · funext k
      exact eq_of_finiteLetterError_eq
        (congrFun (congrArg Prod.fst h) k) (congrFun (congrArg Prod.snd h) k)
    · exact congrArg Prod.fst h
  have hpair := (LambertDigits.Foundations.Entropy.probeInNat S).H_pair_le Y E
  simp only [LambertDigits.Foundations.Entropy.probeInNat_H] at hpair
  have hpi := LambertDigits.Foundations.Entropy.sample_entropy_pi_le_sum (LambertDigits.Foundations.Entropy.probeInNat S) E
  simp only [LambertDigits.Foundations.Entropy.probeInNat_H] at hpi
  have hfano (k : κ) : S.H (fun ω => E ω k) * Real.log 2 ≤
      Real.binEntropy (sampleMismatch S (fun ω => X ω k) (fun ω => Y ω k)) +
        sampleMismatch S (fun ω => X ω k) (fun ω => Y ω k) *
          Real.log (Fintype.card α) := by
    have h := S.H_le_binEntropy (fun ω => E ω k) Fintype.card_pos
      (fun ω _ => finiteLetterError_lt (X ω k) (Y ω k))
    simpa only [E, Finset.sum_filter, finiteLetterError_eq_zero_iff,
      sampleMismatch, ite_not] using h
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun k _ => hfano k)
  have hdet' := mul_le_mul_of_nonneg_right hdet hlog.le
  have hbound : (S.H (fun ω => (X ω, Y ω)) - S.H Y) * Real.log 2 ≤
      ∑ k : κ,
        (Real.binEntropy (sampleMismatch S (fun ω => X ω k) (fun ω => Y ω k)) +
        sampleMismatch S (fun ω => X ω k) (fun ω => Y ω k) *
          Real.log (Fintype.card α)) := by
    rw [sub_mul]
    exact (by linarith :
      S.H (fun ω => (X ω, Y ω)) * Real.log 2 - S.H Y * Real.log 2 ≤
        S.H E * Real.log 2).trans (hpi.trans hsum)
  simp only [LambertDigits.Foundations.Entropy.conditionalEntropyBit, LambertDigits.Foundations.Entropy.discrete_entropy_bit_sample]
  calc
    S.H (fun ω => (X ω, Y ω)) - S.H Y =
        ((S.H (fun ω => (X ω, Y ω)) - S.H Y) * Real.log 2) / Real.log 2 := by
          rw [mul_div_cancel_right₀ _ hlog.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hbound hlog.le
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [add_div, mul_div_assoc, Real.logb]

/-- Finite conditional entropy is integrable for every measurable shift parameter. -/
theorem integrable_conditionalEntropy_array {Θ Ω κ α : Type*}
    [MeasurableSpace Θ] [Countable Ω] [Fintype κ] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Θ) [IsFiniteMeasure μ] (S : LambertDigits.Averages.Sample Ω)
    (X Y : Θ → Ω → κ → α)
    (hX : ∀ ω k, Measurable (fun θ => X θ ω k))
    (hY : ∀ ω k, Measurable (fun θ => Y θ ω k)) :
    Integrable (fun θ => LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S)
      (X θ) (Y θ)) μ := by
  exact LambertDigits.Foundations.Entropy.conditional_entropy_bit_integrable μ
    (LambertDigits.Foundations.Entropy.samples_mass_nonneg S) (LambertDigits.Foundations.Entropy.samples_mass_has_sum S)
    X Y (fun ω => measurable_pi_lambda (hX ω)) (fun ω => measurable_pi_lambda (hY ω))
    (fun _ => Finset.univ) (fun _ => Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (Fintype.card (κ → α)) (Fintype.card (κ → α))
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- The averaged array perturbation estimate used in (M3). Only the coordinate
disagreement averaged over the actual shift probability measure must be small. -/
theorem integral_conditionalEntropy_array_le {Θ Ω κ α : Type*}
    [MeasurableSpace Θ] [Countable Ω] [Fintype κ] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (S : LambertDigits.Averages.Sample Ω)
    (X Y : Θ → Ω → κ → α)
    (hX : ∀ ω k, Measurable (fun θ => X θ ω k))
    (hY : ∀ ω k, Measurable (fun θ => Y θ ω k))
    (ε : ℝ) (hε1 : ε ≤ 1 / 2)
    (hε : ∀ k, (∫ θ, sampleMismatch S (fun ω => X θ ω k) (fun ω => Y θ ω k) ∂μ) ≤ ε) :
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (X θ) (Y θ) ∂μ) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (Fintype.card α) ε := by
  let p : κ → Θ → ℝ := fun k θ =>
    sampleMismatch S (fun ω => X θ ω k) (fun ω => Y θ ω k)
  have hpm (k : κ) : Measurable (p k) :=
    measurable_sampleMismatch S _ _ (fun ω => hX ω k) (fun ω => hY ω k)
  have hp0 (k : κ) (θ : Θ) : 0 ≤ p k θ := sampleMismatch_nonneg S _ _
  have hp1 (k : κ) (θ : Θ) : p k θ ≤ 1 := sampleMismatch_le_one S _ _
  have hcost (k : κ) : Integrable (fun θ =>
      perturbationEntropyCost (Fintype.card α) (p k θ)) μ :=
    integrable_perturbationEntropyCost μ _ _ (hpm k) (hp0 k) (hp1 k)
  calc
    _ ≤ ∫ θ, ∑ k : κ, perturbationEntropyCost (Fintype.card α) (p k θ) ∂μ := by
      exact integral_mono (integrable_conditionalEntropy_array μ S X Y hX hY)
        (integrable_finsetSum _ (fun k _ => hcost k))
        (fun θ => conditionalEntropy_array_le S (X θ) (Y θ))
    _ = ∑ k : κ, ∫ θ, perturbationEntropyCost (Fintype.card α) (p k θ) ∂μ :=
      integral_finsetSum _ (fun k _ => hcost k)
    _ ≤ ∑ _k : κ, perturbationEntropyCost (Fintype.card α) ε := by
      apply Finset.sum_le_sum
      intro k _
      exact integral_perturbationEntropyCost_le μ _ Fintype.card_pos
        (p k) (hpm k) (hp0 k) (hp1 k) ε (hε k) hε1
    _ = _ := by simp

/-- The reverse conditional entropy obeys the same bound on the same joint source. -/
theorem integral_conditionalEntropy_array_symm_le {Θ Ω κ α : Type*}
    [MeasurableSpace Θ] [Countable Ω] [Fintype κ] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (S : LambertDigits.Averages.Sample Ω)
    (X Y : Θ → Ω → κ → α)
    (hX : ∀ ω k, Measurable (fun θ => X θ ω k))
    (hY : ∀ ω k, Measurable (fun θ => Y θ ω k))
    (ε : ℝ) (hε1 : ε ≤ 1 / 2)
    (hε : ∀ k, (∫ θ, sampleMismatch S (fun ω => X θ ω k) (fun ω => Y θ ω k) ∂μ) ≤ ε) :
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (Y θ) (X θ) ∂μ) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (Fintype.card α) ε := by
  apply integral_conditionalEntropy_array_le μ S Y X hY hX ε hε1
  intro k
  simpa only [sampleMismatch_comm S] using hε k

/-- The per-coordinate entropy loss tends to zero with the averaged mismatch. -/
theorem perturbationEntropyCost_tendsto_zero (A : ℕ) :
    Tendsto (perturbationEntropyCost A) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (perturbationEntropyCost A) :=
    (Real.binEntropy_continuous.div_const _).add (continuous_id.mul_const _)
  simpa [perturbationEntropyCost] using hc.tendsto (0 : ℝ)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.conditionalEntropy_array_le
#print axioms LambertDigits.Pisot.Transfer.integral_perturbationEntropyCost_le
#print axioms LambertDigits.Pisot.Transfer.integral_conditionalEntropy_array_le
