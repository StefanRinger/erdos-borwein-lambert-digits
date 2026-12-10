import LambertDigits.MultiValue.Model.Majorant
import LambertDigits.Normality.Divergence.ActiveMean
import LambertDigits.Normality.Divergence.MomentGrowth
import LambertDigits.Normality.Divergence.SourceMoment
import LambertDigits.Normality.Divergence.ActiveTail

/-!
# Fractional moments and forward tails for several values

The positive one-value majorant has exactly the original active mass and
the original fractional exponent. Consequently the existing one-value
mean and pointwise estimates apply to the actual multi-value coefficients
by monotonicity. Only the short finite-source and forward-tail adapters
are repeated; the analytic estimates themselves are reused.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.MultiValue.Model

namespace MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- the unchanged common fractional exponent.
-/
def tailExponent : ℝ := Real.log (3 / 2) / Real.log d.K

/-- positivity of the actual fractional exponent.
-/
theorem tailExponent_pos : 0 < d.tailExponent :=
  d.majorantModel.tailExponent_pos

/-- the fractional exponent is at most one.
-/
theorem tailExponent_le_one : d.tailExponent ≤ 1 :=
  d.majorantModel.tailExponent_le_one

/-- coefficient majorization preserves every
fractional moment with the specified common exponent.
-/
theorem coefficientMoment_le_majorant (n : ℕ) :
    |(d.coeff n : ℝ)| ^ d.tailExponent ≤
      |(d.majorantModel.coeff n : ℝ)| ^ d.tailExponent := by
  apply Real.rpow_le_rpow (abs_nonneg _) _ d.tailExponent_pos.le
  exact (d.abs_coeff_cast_le_majorant_coeff n).trans (le_abs_self _)

end MultiValueData

/-- the same active-prime fractional profile bounds
the original unnormalized multi-value coefficient product.
-/
theorem coefficientMoment_le_activeProfile {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ^ d.tailExponent ≤
      (∏ p ∈ d.S₀, d.C p) ^ d.tailExponent *
        LambertDigits.Normality.Divergence.primeProfile
          (LambertDigits.Normality.Divergence.activeWeight ((d.S₀ : Set ℕ) ∪ d.P₀)) n :=
  (d.coefficientMoment_le_majorant n).trans
    (LambertDigits.Normality.Divergence.coefficientMoment_le_activeProfile d.majorantModel hn)

/-- the active mean bound with the actual total
reciprocal mass and the unchanged local growth exponent.
-/
theorem activeMeanBound {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊, |(d.coeff n : ℝ)| ^ d.tailExponent) ≤
        C * x * Real.exp (d.activeMass x / 2) := by
  obtain ⟨C, hC, hbound⟩ := LambertDigits.Normality.Divergence.activeMeanBound d.majorantModel
  refine ⟨C, hC, ?_⟩
  intro x hx
  exact (sum_le_sum (fun n _ => d.coefficientMoment_le_majorant n)).trans
    (hbound x hx)

/-- the active mean estimate for an arbitrary
sequence represented by the multi-value local product on positive indices.
-/
theorem activeMeanBound_of_representation {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {u : ℕ → ℤ}
    (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (∑ n ∈ Ioc 0 ⌊x⌋₊, |(u n : ℝ)| ^ d.tailExponent) ≤
        C * x * Real.exp (d.activeMass x / 2) := by
  obtain ⟨C, hC, hbound⟩ := activeMeanBound d
  refine ⟨C, hC, ?_⟩
  intro x hx
  convert hbound x hx using 1
  apply sum_congr rfl
  intro n hn
  rw [hu n (mem_Ioc.mp hn).1]

/-- linear pointwise growth of the specified
fractional moment, with the original exceptional growth constant.
-/
theorem coefficientMoment_le_linear {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ^ d.tailExponent ≤
      (∏ p ∈ d.S₀, d.C p) ^ d.tailExponent * (n : ℝ) :=
  (d.coefficientMoment_le_majorant n).trans
    (LambertDigits.Normality.Divergence.coefficientMoment_le_linear d.majorantModel hn)

/-- the pointwise estimate imposes no condition on
the unused zeroth coefficient.
-/
theorem activeMomentPointwiseBound {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {u : ℕ → ℤ}
    (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |(u n : ℝ)| ^ d.tailExponent ≤ C * (n : ℝ) := by
  refine ⟨(∏ p ∈ d.S₀, d.C p) ^ d.tailExponent, ?_, ?_⟩
  · exact Real.rpow_pos_of_pos
      (prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one (d.one_le_C p hp))) _
  · intro n hn
    rw [hu n hn]
    exact coefficientMoment_le_linear d hn

/-- a finite source with bounded weights and fibers
inherits the actual active mean estimate.
-/
theorem activeSourceMomentBound {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {u : ℕ → ℤ}
    (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
      (m : Ω → ℕ) (D : ℕ) (N : ℝ), 1 ≤ N →
      (∀ ω ∈ s, w ω ≤ 2 / N) →
      (∀ ω ∈ s, m ω ∈ Ioc 0 ⌊4 * N⌋₊) →
      (∀ n ∈ Ioc 0 ⌊4 * N⌋₊,
        (s.filter (fun ω => m ω = n)).card ≤ D) →
      (∑ ω ∈ s, w ω * |(u (m ω) : ℝ)| ^ d.tailExponent) ≤
        C * (D : ℝ) * Real.exp (d.activeMass (4 * N) / 2) := by
  obtain ⟨C, hC, hmean⟩ := activeMeanBound_of_representation d hu
  refine ⟨8 * C, by positivity, ?_⟩
  intro Ω s w m D N hN hw hm hfiber
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hmean4 := hmean (4 * N) (by linarith)
  calc
    _ ≤ (2 / N) * (D : ℝ) *
        ∑ n ∈ Ioc 0 ⌊4 * N⌋₊, |(u n : ℝ)| ^ d.tailExponent :=
      LambertDigits.Normality.Divergence.weighted_sum_comp_le_of_fiberBound s _ w m _ D
        (by positivity) (fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
        hw hm hfiber
    _ ≤ (2 / N) * (D : ℝ) *
        (C * (4 * N) * Real.exp (d.activeMass (4 * N) / 2)) :=
      mul_le_mul_of_nonneg_left hmean4 (by positivity)
    _ = _ := by field_simp; ring

/-- the actual infinite absolute forward tail has
the same fractional-moment estimate on every admissible finite source.
-/
theorem activeForwardTailBound {r : ℕ} {a : Fin r → ℕ}
    (d : MultiValueData a) {u : ℕ → ℤ}
    (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
      (m : Ω → ℕ) (D K ell H : ℕ) (N β : ℝ),
      1 ≤ N → 1 < β → (K : ℝ) ≤ 2 * N →
      (∀ ω ∈ s, 0 ≤ w ω) → (∑ ω ∈ s, w ω) ≤ 1 →
      (∀ ω ∈ s, w ω ≤ 2 / N) →
      (∀ ω ∈ s, m ω ≤ K) →
      (∀ n : ℕ, (s.filter (fun ω => m ω = n)).card ≤ D) →
      2 * ell ≤ K →
      (∑ ω ∈ s, w ω *
        (LambertDigits.Normality.Divergence.scaledForwardTail u β (m ω) ell H) ^ d.tailExponent) ≤
        (C * (D : ℝ) * Real.exp (d.activeMass (4 * N) / 2)) *
          ((β ^ d.tailExponent)⁻¹) ^ (H + 1) /
            (1 - (β ^ d.tailExponent)⁻¹) +
          LambertDigits.Normality.Divergence.fractionalForwardError β d.tailExponent T K := by
  obtain ⟨C, hC, hsource⟩ := activeSourceMomentBound d hu
  obtain ⟨T, hT, hpoint⟩ := activeMomentPointwiseBound d hu
  refine ⟨C, T, hC, hT, ?_⟩
  intro Ω s w m D K ell H N β hN hβ hKN hw hwsum hwN hm hfiber hrK
  have hmoment (j : ℕ) (hj : j < K) :
      (∑ ω ∈ s, w ω * |(u (m ω + j + 1) : ℝ)| ^ d.tailExponent) ≤
        C * (D : ℝ) * Real.exp (d.activeMass (4 * N) / 2) := by
    apply hsource s w (fun ω => m ω + j + 1) D N hN hwN
    · intro ω hω
      apply mem_Ioc.mpr
      constructor
      · omega
      · apply (Nat.le_floor_iff (by positivity : 0 ≤ 4 * N)).mpr
        have hidx : m ω + j + 1 ≤ 2 * K := by have := hm ω hω; omega
        have hidxR : (m ω + j + 1 : ℕ) ≤ (2 : ℝ) * K := by exact_mod_cast hidx
        linarith
    · intro n _
      exact LambertDigits.Normality.Divergence.fiberBound_nat_shift s m D hfiber j n
  exact LambertDigits.Normality.Divergence.weighted_scaledForwardTail_moment_le s w hw hwsum hβ
    d.tailExponent_pos d.tailExponent_le_one hT.le (by positivity)
    u hpoint m hm hmoment hrK H

end LambertDigits.MultiValue.Model
