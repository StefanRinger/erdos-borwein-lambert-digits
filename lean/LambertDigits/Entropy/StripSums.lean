import LambertDigits.Entropy.Strip
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Concrete geometric sums of strip errors -/

noncomputable section
open Finset MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology

namespace LambertDigits.Entropy

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

def stripOrbitError (D : PisotSpectralData A β) (r k : ℕ) : ℝ :=
  (β ^ r)⁻¹ * β ^ k * ‖D.eigenvector‖ + D.bound * D.rho ^ k

theorem stripOrbitError_nonneg (D : PisotSpectralData A β) (hβ : 1 < β)
    (r k : ℕ) : 0 ≤ stripOrbitError D r k := by
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ.le
  exact add_nonneg
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hβ0 _))
      (pow_nonneg hβ0 _)) (norm_nonneg _))
    (mul_nonneg D.bound_nonneg (pow_nonneg D.rho_pos.le _))

/-- The stable geometric sum, without an asymptotic placeholder. -/
theorem stable_geometric_sum_le (D : PisotSpectralData A β) (r : ℕ) :
    (∑ k ∈ range r, D.rho ^ k) ≤ 1 / (1 - D.rho) := by
  simpa using (geom_sum_Ico_le_of_lt_one D.rho_pos.le D.rho_lt_one (m := 0) (n := r))

/-- The expanding geometric sum after multiplication by β⁻ʳ. -/
theorem expanding_geometric_sum_le (hβ : 1 < β) (r : ℕ) :
    (β ^ r)⁻¹ * (∑ k ∈ range r, β ^ k) ≤ 1 / (β - 1) := by
  have hp : 0 < β ^ r := pow_pos (lt_trans zero_lt_one hβ) r
  have hd : 0 < β - 1 := sub_pos.mpr hβ
  rw [geom_sum_eq hβ.ne']
  calc
    _ ≤ (β ^ r)⁻¹ * (β ^ r / (β - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      apply div_le_div_of_nonneg_right _ hd.le
      linarith
    _ = _ := by field_simp

/-- The entire A2 error sum stays bounded independently of r. -/
theorem stripOrbitError_sum_le (D : PisotSpectralData A β) (hβ : 1 < β) (r : ℕ) :
    (∑ k ∈ range r, stripOrbitError D r k) ≤
      ‖D.eigenvector‖ / (β - 1) + D.bound / (1 - D.rho) := by
  have he := expanding_geometric_sum_le hβ r
  have hs := stable_geometric_sum_le D r
  calc
    _ = ‖D.eigenvector‖ * ((β ^ r)⁻¹ * ∑ k ∈ range r, β ^ k) +
        D.bound * ∑ k ∈ range r, D.rho ^ k := by
      simp only [stripOrbitError, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ ‖D.eigenvector‖ * (1 / (β - 1)) + D.bound * (1 / (1 - D.rho)) :=
      add_le_add (mul_le_mul_of_nonneg_left he (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hs D.bound_nonneg)
    _ = _ := by ring

/-- At a fixed Fourier window, a coarser but simple oscillation form suffices. -/
theorem stripOrbitError_sum_window_le (D : PisotSpectralData A β) (hβ : 1 < β)
    (r N : ℕ) :
    (∑ k ∈ range N, stripOrbitError D r k) ≤
      (N : ℝ) * ((β ^ r)⁻¹ * β ^ N * ‖D.eigenvector‖) + D.bound / (1 - D.rho) := by
  have hp : (∑ k ∈ range N, β ^ k) ≤ (N : ℝ) * β ^ N := by
    calc
      _ ≤ ∑ _k ∈ range N, β ^ N := by
        apply sum_le_sum
        intro k hk
        exact pow_le_pow_right₀ hβ.le (le_of_lt (mem_range.mp hk))
      _ = _ := by simp [mul_comm]
  have hs := stable_geometric_sum_le D N
  calc
    _ = ((β ^ r)⁻¹ * ‖D.eigenvector‖) * (∑ k ∈ range N, β ^ k) +
        D.bound * ∑ k ∈ range N, D.rho ^ k := by
      simp only [stripOrbitError, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ ((β ^ r)⁻¹ * ‖D.eigenvector‖) * ((N : ℝ) * β ^ N) +
        D.bound * (1 / (1 - D.rho)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hp
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_trans zero_le_one hβ.le) _))
            (norm_nonneg _))
      · exact mul_le_mul_of_nonneg_left hs D.bound_nonneg
    _ = _ := by ring

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.stripOrbitError_sum_le
#print axioms LambertDigits.Entropy.stripOrbitError_sum_window_le
