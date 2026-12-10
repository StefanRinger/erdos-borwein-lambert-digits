import LambertDigits.Normality.Divergence.Converse.PeriodicMetric
import LambertDigits.Normality.Divergence.Pisot.SpectralParameters

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Averages.MatrixCore
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the fractional first moment of every geometric vector kernel is summable. -/
theorem weighted_fractional_kernel_summable {V : Type*} [NormedAddCommGroup V]
    (b : ℕ → V) {B ρ η : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) (hb : ∀ j, ‖b j‖ ≤ B * ρ ^ j) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖b j‖ ^ η) := by
  have hγ0 : 0 ≤ ρ ^ η := Real.rpow_nonneg hρ0 _
  have hγ1 : ρ ^ η < 1 := Real.rpow_lt_one hρ0 hρ1 hη
  have hγnorm : ‖ρ ^ η‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hγ0]
  have hg := summable_geometric_of_norm_lt_one hγnorm
  have hj := (hasSum_coe_mul_geometric_of_norm_lt_one hγnorm).summable
  have hs : Summable (fun j : ℕ => ((j : ℝ) + 2) * (ρ ^ η) ^ j) := by
    convert hj.add (hg.mul_left 2) using 1
    funext j
    ring
  refine (hs.mul_left (B ^ η)).of_nonneg_of_le (fun j => by positivity) ?_
  intro j
  have hh := Real.rpow_le_rpow (norm_nonneg _) (hb j) hη.le
  rw [Real.mul_rpow hB (pow_nonneg hρ0 _), ← Real.rpow_natCast_mul hρ0 j η,
    mul_comm (j : ℝ) η, Real.rpow_mul_natCast hρ0 η j] at hh
  calc
    _ ≤ ((j : ℝ) + 2) * (B ^ η * (ρ ^ η) ^ j) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Paper: transfer:periodic-approximation (Lemma A.10), a weighted nonnegative kernel controls its unweighted mass. -/
theorem kernel_summable_of_weighted {w : ℕ → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hw : Summable (fun j : ℕ => ((j : ℝ) + 2) * w j)) : Summable w := by
  refine hw.of_nonneg_of_le hw0 ?_
  intro j
  nlinarith [hw0 j, Nat.cast_nonneg (α := ℝ) j]

/-- Paper: transfer:periodic-approximation (Lemma A.10), the actual expanding matrix kernel. -/
def matrixForwardKernel {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (v : Fin q → ℤ) (j : ℕ) : Fin q → ℝ :=
  (β ^ (j + 1))⁻¹ • expandingPart A β v

/-- Paper: transfer:periodic-approximation (Lemma A.10), the actual contracting matrix kernel. -/
def matrixStableKernel {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ)
    (j : ℕ) : Fin q → ℝ :=
  (integerMatrixEquiv A hA.det_ne_zero ^ j) (D.stableProjection (intVectorCast v))

/-- Paper: transfer:periodic-approximation (Lemma A.10), the expanding fractional matrix kernel has a finite first moment. -/
theorem matrixForwardKernel_fractional_summable {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) {β η : ℝ} (hβ : 1 < β) (hη : 0 < η)
    (v : Fin q → ℤ) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖matrixForwardKernel A β v j‖ ^ η) := by
  have hβ0 : 0 < β := by linarith
  apply weighted_fractional_kernel_summable _
    (show 0 ≤ β⁻¹ * ‖expandingPart A β v‖ by positivity)
    (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ) hη
  intro j
  simp only [matrixForwardKernel, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), inv_pow, pow_succ]
  exact le_of_eq (by ring)

/-- Paper: transfer:periodic-approximation (Lemma A.10), the contracting fractional matrix kernel has a finite first moment. -/
theorem matrixStableKernel_fractional_summable {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β η : ℝ} (hA : IsPisotMatrix A β)
    (D : PisotSpectralData A β) (hη : 0 < η) (v : Fin q → ℤ) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖matrixStableKernel hA D v j‖ ^ η) :=
  weighted_fractional_kernel_summable _ (Pisot.stableNormBound_nonneg D v)
    (Pisot.stableRate_pos D).le (Pisot.stableRate_lt_one D) hη
    (Pisot.stableNormBound_decay hA D v)

/-- Paper: transfer:periodic-approximation (Lemma A.10), the finite constant is independent of every periodic approximant. -/
def matrixFractionalKernelMass {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ) (η : ℝ) : ℝ :=
  (∑' j : ℕ, ((j : ℝ) + 2) * ‖matrixForwardKernel A β v j‖ ^ η) +
    ∑' j : ℕ, ‖matrixStableKernel hA D v j‖ ^ η

/-- Paper: transfer:periodic-approximation (Lemma A.10), the common kernel constant is nonnegative. -/
theorem matrixFractionalKernelMass_nonneg {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (D : PisotSpectralData A β) (v : Fin q → ℤ) (η : ℝ) :
    0 ≤ matrixFractionalKernelMass hA D v η := by
  unfold matrixFractionalKernelMass
  positivity

#check @weighted_fractional_kernel_summable
#print axioms weighted_fractional_kernel_summable
#check @kernel_summable_of_weighted
#print axioms kernel_summable_of_weighted
#check @matrixForwardKernel
#print axioms matrixForwardKernel
#check @matrixStableKernel
#print axioms matrixStableKernel
#check @matrixForwardKernel_fractional_summable
#print axioms matrixForwardKernel_fractional_summable
#check @matrixStableKernel_fractional_summable
#print axioms matrixStableKernel_fractional_summable
#check @matrixFractionalKernelMass
#print axioms matrixFractionalKernelMass
#check @matrixFractionalKernelMass_nonneg
#print axioms matrixFractionalKernelMass_nonneg
end LambertDigits.Normality.Divergence.Converse
