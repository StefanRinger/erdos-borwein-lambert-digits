import LambertDigits.Collision.PeriodicPoissonLimit

/-! # The existing periodic kernel grid at a fixed integer dilation -/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical

namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The positive Poisson sum for a fixed prime value `c`, retaining every
positive source gap and its fixed periodic pair weight. -/
def scaledPeriodicPoissonSum (c : ℕ) (A : ℤ → ℂ) (μ L : ℝ) (K : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 K, A b * poissonDifferenceMean μ
    (fun J => kernel L ((J : ℝ) - (b : ℝ) / c))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine symmetric sum includes the zero gap before taking the
Poisson expectation and halving. -/
def scaledPeriodicKernelSum (c : ℕ) (A : ℤ → ℂ) (L : ℝ) (K : ℕ) (J : ℤ) : ℂ :=
  A 0 * kernel L J + ∑ b ∈ Icc 1 K,
    (A b * kernel L ((J : ℝ) - (b : ℝ) / c) +
      A (-(b : ℤ)) * kernel L ((J : ℝ) + (b : ℝ) / c))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The fixed denominator in the source defect is exactly a change of
kernel width, with its indispensable factor `c`. -/
theorem kernelFixedDivision {c : ℕ} (hc : 0 < c) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    kernel L (x / c) = (c : ℂ) * kernel ((c : ℝ) * L) x := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h := kernel_rescale (L := (c : ℝ) * L) (q := (c : ℝ))
    (mul_pos hcR hL) hcR (x / c)
  have harg : (c : ℝ) * (x / c) = x := by field_simp
  have hwidth : (c : ℝ) * L / c = L := by field_simp
  rw [harg, hwidth] at h
  push_cast at h
  calc
    _ = (c : ℂ) * ((c : ℂ)⁻¹ * kernel L (x / c)) := by simp [hcC]
    _ = _ := by rw [← h]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
No new grid estimate is used: the scaled sum is the already proved
periodic grid at the integer centre `c*J` and width `c*L`. -/
theorem scaledPeriodicKernelSumEq {c : ℕ} (hc : 0 < c) {L : ℝ} (hL : 0 < L)
    (A : ℤ → ℂ) (K : ℕ) (J : ℤ) :
    scaledPeriodicKernelSum c A L K J =
      (c : ℂ) * periodicKernelSymmetricSum A ((c : ℝ) * L) K ((c : ℤ) * J) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hzero : (J : ℝ) = ((c : ℝ) * J) / c := by field_simp
  have hminus (b : ℕ) : (J : ℝ) - (b : ℝ) / c = ((c : ℝ) * J - b) / c := by
    field_simp
  have hplus (b : ℕ) : (J : ℝ) + (b : ℝ) / c = ((c : ℝ) * J + b) / c := by
    field_simp
  have hz : kernel L (J : ℝ) = (c : ℂ) * kernel ((c : ℝ) * L) ((c : ℝ) * J) := by
    calc
      _ = kernel L (((c : ℝ) * J) / c) := congrArg (kernel L) hzero
      _ = _ := kernelFixedDivision hc hL _
  have hm (b : ℕ) : kernel L ((J : ℝ) - (b : ℝ) / c) =
      (c : ℂ) * kernel ((c : ℝ) * L) ((c : ℝ) * J - b) := by
    rw [hminus]
    exact kernelFixedDivision hc hL _
  have hp (b : ℕ) : kernel L ((J : ℝ) + (b : ℝ) / c) =
      (c : ℂ) * kernel ((c : ℝ) * L) ((c : ℝ) * J + b) := by
    rw [hplus]
    exact kernelFixedDivision hc hL _
  unfold scaledPeriodicKernelSum periodicKernelSymmetricSum
  simp only [Int.cast_mul, Int.cast_natCast]
  simp_rw [hz, hm, hp]
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro b hb
    ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A fixed dilation multiplies the uniform symmetric-kernel bound by `c`. -/
theorem scaledPeriodicKernelSumNormBound {c : ℕ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L → ∀ K : ℕ,
      ∀ A : ℤ → ℂ, (∀ b, ‖A b‖ ≤ 1) → ∀ J : ℤ,
        ‖scaledPeriodicKernelSum c A L K J‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := periodicKernelSymmetricSum_norm_bound
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨(c : ℝ) * B, by positivity, ?_⟩
  intro L hL K A hA J
  rw [scaledPeriodicKernelSumEq hc (by linarith), norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (hbound _ (by nlinarith) K A hA _) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The existing central grid bound applies whenever the Poisson difference
is at most `K/(2*c)`; the limiting period mean is multiplied by `c`. -/
theorem scaledPeriodicKernelSumCentralBound {c : ℕ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ L : ℝ, 2 * (q : ℝ) ≤ L →
      ∀ K : ℕ, 1 ≤ K → ∀ A : ℤ → ℂ, Function.Periodic A (q : ℤ) →
        (∀ b, ‖A b‖ ≤ 1) → ∀ J : ℤ, |(J : ℝ)| ≤ (K : ℝ) / (2 * c) →
          ‖scaledPeriodicKernelSum c A L K J -
            (c : ℂ) * periodicWeightMean q A‖ ≤ C * L / K := by
  obtain ⟨C, hC, hcentral⟩ := periodicKernelSymmetricSum_truncation_bound
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine ⟨(c : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro q hq L hL K hK A hper hA J hJ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hLp : 0 < L := by linarith
  have hcentre : |(((c : ℤ) * J : ℤ) : ℝ)| ≤ (K : ℝ) / 2 := by
    simp only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hcR]
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (c : ℝ))).mp hJ
    linarith
  rw [scaledPeriodicKernelSumEq hc hLp, ← mul_sub, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (c : ℝ) * (C * ((c : ℝ) * L) / K) :=
      mul_le_mul_of_nonneg_left
        (hcentral q hq _ (by nlinarith) K hK A hper hA _ hcentre) hcR.le
    _ = _ := by ring

end LambertDigits.Additive
