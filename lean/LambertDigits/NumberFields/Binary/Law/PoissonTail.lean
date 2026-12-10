import LambertDigits.NumberFields.Binary.Law.PoissonDifference
import LambertDigits.Binary.ScaledPoissonKernel

/-! # Explicit collision-window tails for the genuine weighted source -/
noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson
variable {ι : Type} [Fintype ι]

/-- A fixed finite constant determined solely by the actual integer weights. -/
def squareWeightSum (w : ι → ℕ) : ℝ := ∑ i, (w i : ℝ)^2

theorem squareWeightSum_nonneg (w : ι → ℕ) : 0 ≤ squareWeightSum w :=
  sum_nonneg (fun i _ => sq_nonneg _)

/-- The exact variance has a uniform bound when the total class mass is bounded. -/
theorem variance_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {L : ℝ} (hL : (∑ i, μ i) ≤ 2 * L) :
    variance w μ ≤ 4 * squareWeightSum w * L := by
  have hlocal (i : ι) : μ i ≤ 2 * L :=
    (single_le_sum (fun j _ => hμ j) (mem_univ i)).trans hL
  have hh : (∑ i, (w i : ℝ)^2 * μ i) ≤ (∑ i, (w i : ℝ)^2) * (2 * L) := by
    rw [sum_mul]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlocal i) (sq_nonneg _))
  unfold variance squareWeightSum
  nlinarith

/-- Exact polynomial tail budget on the physical divided gap window. -/
def scaledTailRate (w : ι → ℕ) (t : ℕ) (X : ℝ) : ℝ :=
  64 * squareWeightSum w * (t : ℝ)^2 / lambda X^3

theorem tail_scaled_le (w : ι → ℕ) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {t : ℕ} (ht : 0 < t) {X : ℝ} (hlam : 1 ≤ lambda X)
    (hmass : (∑ i, μ i) ≤ 2 * lambda X)
    (hK : lambda X^2 / (2 * (t : ℝ)) ≤ scaledCollisionCutoff t X) :
    tail w μ hμ ((scaledCollisionCutoff t X : ℝ) / 2) ≤ scaledTailRate w t X := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hlam0 : 0 < lambda X := by linarith
  have hsmall : 0 < lambda X^2 / (2 * (t : ℝ)) := by positivity
  have hK0 : (0 : ℝ) < scaledCollisionCutoff t X := hsmall.trans_le hK
  have hsq : (lambda X^2 / (2 * (t : ℝ)))^2 ≤
      (scaledCollisionCutoff t X : ℝ)^2 := by gcongr
  have hW := squareWeightSum_nonneg w
  calc
    _ ≤ variance w μ / ((scaledCollisionCutoff t X : ℝ) / 2)^2 :=
      tail_le w μ hμ (by positivity)
    _ = 4 * variance w μ / (scaledCollisionCutoff t X : ℝ)^2 := by ring
    _ ≤ 4 * (4 * squareWeightSum w * lambda X) /
        (scaledCollisionCutoff t X : ℝ)^2 :=
      div_le_div_of_nonneg_right (by nlinarith [variance_le w μ hμ hmass]) (sq_nonneg _)
    _ ≤ 4 * (4 * squareWeightSum w * lambda X) /
        (lambda X^2 / (2 * (t : ℝ)))^2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hsmall 2) hsq
    _ = scaledTailRate w t X := by
      unfold scaledTailRate
      field_simp
      ring

theorem scaledTailRate_tendsto (w : ι → ℕ) (t : ℕ) :
    Tendsto (scaledTailRate w t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp lambda_tendsto)

#print axioms variance_le
#print axioms tail_scaled_le
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
