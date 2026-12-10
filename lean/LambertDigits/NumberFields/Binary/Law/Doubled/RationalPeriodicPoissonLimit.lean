import LambertDigits.NumberFields.Binary.Law.Doubled.Rates
import LambertDigits.Partial.RationalPeriodicKernel
import LambertDigits.NumberFields.Binary.Law.RationalKernelHalving
import LambertDigits.NumberFields.Binary.Law.PoissonTail
import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftModel

/-!
# Doubled width: Uniform rational periodic Poisson limits

The original rational slope and actual active mean are retained. The active Poisson mean is not
replaced by the full prime mean: all limits are first proved uniformly
for every `0 ≤ μ ≤ 2λ` and only then specialized to the actual active set.
-/

noncomputable section
open LambertDigits.NumberFields.Binary.Law.WeightedPoisson
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law.Doubled.WeightedPoisson
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} [Fintype ι] (w : ι → ℕ)
open LambertDigits.Partial (rationalSymmetricKernelSum rationalSymmetricKernelNormBound
  rationalSymmetricKernelCentralBound)

/-- the Poisson
complement of the actual rational central window is negligible.
-/
theorem rationalPoissonTailRate {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {X : ℝ} {μ : ι → ℝ} (hlam : 1 ≤ lambda X) (hμ : ∀ i, 0 ≤ μ i) (hμup : (∑ i, μ i) ≤ 2 * lambda X) :
    tail w μ hμ (((r : ℝ) / t) * H X / 2) ≤
      (16 * squareWeightSum w / ((r : ℝ) / t) ^ 2) / lambda X ^ (3 : ℕ) := by
  let α : ℝ := (r : ℝ) / t
  have hα : 0 < α := by dsimp [α]; positivity
  have hlam0 : 0 < lambda X := by linarith
  have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
  have hH0 : (0 : ℝ) < H X := (sq_pos_of_pos hlam0).trans_le hH
  have hHsq : lambda X ^ (4 : ℕ) ≤ (H X : ℝ) ^ (2 : ℕ) := by
    calc
      lambda X ^ (4 : ℕ) = (lambda X ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ _ := by gcongr
  change tail w μ hμ (α * H X / 2) ≤ (16 * squareWeightSum w / α ^ 2) / lambda X ^ (3 : ℕ)
  have hW := squareWeightSum_nonneg w
  calc
    _ ≤ variance w μ / (α * H X / 2) ^ (2 : ℕ) :=
      tail_le w μ hμ (by positivity)
    _ = 4 * variance w μ / (α * H X) ^ (2 : ℕ) := by ring
    _ ≤ 4 * (4 * squareWeightSum w * lambda X) / (α * H X) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (by nlinarith [variance_le w μ hμ hμup]) (sq_nonneg _)
    _ = (16 * squareWeightSum w / α ^ 2) * lambda X / (H X : ℝ) ^ (2 : ℕ) := by field_simp <;> ring
    _ ≤ (16 * squareWeightSum w / α ^ 2) * lambda X / lambda X ^ (4 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlam0 4) hHsq
    _ = _ := by field_simp <;> ring

/-- averaging a
bounded signed rational kernel uses only its central bound and the genuine
Poisson second-moment tail.
-/
theorem rationalPeriodicPoissonError (r t : ℕ) {μ : ι → ℝ} {L a B : ℝ} {K : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (ha : 0 ≤ a) (hB : 0 ≤ B) (A : ℤ → ℂ) (m : ℂ)
    (hglobal : ∀ J, ‖rationalSymmetricKernelSum r t A L K J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ ((r : ℝ) / t) * K / 2 →
      ‖rationalSymmetricKernelSum r t A L K J - m‖ ≤ a) :
    ‖rawMean w μ (rationalSymmetricKernelSum r t A L K) - m‖ ≤
      a + (B + ‖m‖) * tail w μ hμ (((r : ℝ) / t) * K / 2) := by
  simp only [rawMean_eq_mean w μ hμ]
  have hsub := mean_sub w μ hμ
    (rationalSymmetricKernelSum r t A L K) (fun _ => m)
    (M := max B ‖m‖) (fun J => (hglobal J).trans (le_max_left _ _))
    (fun J => le_max_right B ‖m‖)
  rw [mean_const w μ hμ m] at hsub
  rw [hsub]
  apply mean_two_bounds w μ hμ ha (add_nonneg hB (norm_nonneg m)) _ _ hcentral
  intro J
  exact (norm_sub_le _ _).trans (add_le_add (hglobal J) le_rfl)

/-- The signed periodic rational
kernel converges uniformly over all active means to t/r times its period mean.
-/
theorem rationalPeriodicSymmetricPoissonUniform {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) → (∑ i, μ i) ≤ 2 * lambda X →
      ‖rawMean w μ (rationalSymmetricKernelSum r t A (doubleWidth X) (H X)) -
        ((t : ℂ) / r) * periodicWeightMean q A‖ ≤ ε := by
  obtain ⟨B, hB, hglobal⟩ := rationalSymmetricKernelNormBound hr ht
  obtain ⟨C, hC, hcentral⟩ := rationalSymmetricKernelCentralBound hr ht
  let m : ℂ := ((t : ℂ) / r) * periodicWeightMean q A
  let tailC : ℝ := 16 * squareWeightSum w / ((r : ℝ) / t) ^ 2
  have htailRate : Tendsto (fun X => (B + ‖m‖) * (tailC / lambda X ^ (3 : ℕ)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun X => tailC / lambda X ^ (3 : ℕ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)
    simpa only [mul_zero] using hbase.const_mul (B + ‖m‖)
  have htotal : Tendsto (fun X => C * (doubleWidth X / (H X : ℝ)) +
      (B + ‖m‖) * (tailC / lambda X ^ (3 : ℕ))) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (doubleWidth_div_H_tendsto.const_mul C).add htailRate
  filter_upwards [lambda_tendsto.eventually_ge_atTop 1,
    doubleWidth_tendsto.eventually_ge_atTop 1,
    doubleWidth_tendsto.eventually_ge_atTop (2 * ((r : ℝ) * q / t)),
    htotal.eventually (ge_mem_nhds hε)] with X hlam hL hgrid herror
  intro μ hμ hμup
  have hKcast : (1 : ℝ) ≤ H X :=
    (one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (2 : ℕ)).trans (Nat.le_ceil _)
  have hK : 1 ≤ H X := by exact_mod_cast hKcast
  have htail := rationalPoissonTailRate w hr ht hlam hμ hμup
  have hs := rationalPeriodicPoissonError w r t hμ (by positivity) hB.le A m
    (hglobal (doubleWidth X) hL (H X) A hA)
    (hcentral q hq (doubleWidth X) hL hgrid (H X) hK A hper hA)
  refine hs.trans (le_trans ?_ herror)
  calc
    C * doubleWidth X / (H X : ℝ) + (B + ‖m‖) *
        tail w μ hμ (((r : ℝ) / t) * H X / 2) ≤
      C * doubleWidth X / (H X : ℝ) + (B + ‖m‖) * (tailC / lambda X ^ (3 : ℕ)) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htail (add_nonneg hB.le (norm_nonneg _)))
    _ = _ := by ring

/-- The positive unordered
rational model has limit t/(2r) times the fixed period mean.
-/
theorem rationalPeriodicPositivePoissonUniform {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ μ : ι → ℝ, (∀ i, 0 ≤ μ i) → (∑ i, μ i) ≤ 2 * lambda X →
      ‖rationalPositiveKernelSum w r t A μ (doubleWidth X) (H X) -
        (((t : ℂ) / r) * periodicWeightMean q A) / 2‖ ≤ ε := by
  obtain ⟨C, hC, hkernel⟩ := kernel_uniform_bound
  have hzero : Tendsto (fun X => C / doubleWidth X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop doubleWidth_tendsto
  filter_upwards [rationalPeriodicSymmetricPoissonUniform w hr ht hq A hper hA ε hε,
    hzero.eventually (ge_mem_nhds hε), doubleWidth_tendsto.eventually_gt_atTop 0]
    with X hsym hnull hL
  intro μ hμ hμup
  have hz : ‖A 0 * rawMean w μ (fun J => kernel (doubleWidth X) J)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖rawMean w μ (fun J => kernel (doubleWidth X) J)‖ :=
        mul_le_mul_of_nonneg_right (hA 0) (norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ C / doubleWidth X := norm_mean_le w μ hμ _
        (fun J => hkernel (doubleWidth X) hL J)
      _ ≤ ε := hnull
  have hh := rationalKernelHalvingBound w r t hμ hL A hA heven
    (((t : ℂ) / r) * periodicWeightMean q A) (hsym μ hμ hμup) hz
  simpa only [show (ε + ε) / 2 = ε by ring] using hh

/-- the real prime-class means are retained
in the exact positive-gap rational model limit.
-/
theorem rationalColoredPeriodicModelUniform (color : ℕ → ι) {r t q : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 < q)
    (A : ℤ → ℂ) (hper : Function.Periodic A (q : ℤ))
    (hA : ∀ b, ‖A b‖ ≤ 1) (heven : ∀ b, A (-b) = A b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖rationalPositiveKernelSum w r t A (coloredMeans (twoShiftPrimeWindow X u) color) (doubleWidth X) (H X) -
        (((t : ℂ) / r) * periodicWeightMean q A) / 2‖ ≤ ε := by
  filter_upwards [rationalPeriodicPositivePoissonUniform w hr ht hq A hper hA heven ε hε,
    colored_means_uniform_le_two_lambda (ι := ι)] with X hkernel hμ
  intro u hu
  exact hkernel _ (colored_means_nonneg (twoShiftPrimeWindow X u) color) (hμ color u hu)

end LambertDigits.NumberFields.Binary.Law.Doubled.WeightedPoisson
