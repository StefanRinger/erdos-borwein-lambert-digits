import LambertDigits.Entropy.StripSums
import LambertDigits.Entropy.FourierSpectrum

/-!
# Finite cell representatives and Fourier oscillation

Selection is used only for one fixed shift. The subsequent integral
inequality contains only relative entropies already shown integrable;
no measurable selection is required.
-/

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology

namespace LambertDigits.Entropy

/-- A representative of every nonempty finite observation cell. -/
def observationRepresentative {q : ℕ} {α : Type}
    (F : UnitAddTorus (Fin q) → α) (a : α) : UnitAddTorus (Fin q) :=
  if h : ∃ x, F x = a then Classical.choose h else 0

theorem observationRepresentative_spec {q : ℕ} {α : Type}
    (F : UnitAddTorus (Fin q) → α) (x : UnitAddTorus (Fin q)) :
    F (observationRepresentative F (F x)) = F x := by
  have h : ∃ y, F y = F x := ⟨x, rfl⟩
  rw [observationRepresentative, dif_pos h]
  exact Classical.choose_spec h

variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

/-- The error convenient for the ordered double limit. -/
def stripFourierError (D : PisotSpectralData A β) (k : Fin q → ℤ)
    (r N : ℕ) : ℝ :=
  (β ^ r)⁻¹ * (fourierLipschitzConstant k * β ^ N * ‖D.eigenvector‖) +
    (fourierLipschitzConstant k * D.bound / (1 - D.rho)) / (N : ℝ)

theorem stripFourierError_nonneg (D : PisotSpectralData A β)
    (hβ : 1 < β) (k : Fin q → ℤ) (r N : ℕ) : 0 ≤ stripFourierError D k r N := by
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ.le
  have hρ : 0 ≤ 1 - D.rho := sub_nonneg.mpr D.rho_lt_one.le
  unfold stripFourierError
  exact add_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg hβ0 _))
      (mul_nonneg (mul_nonneg (fourierLipschitzConstant_nonneg k) (pow_nonneg hβ0 _))
        (norm_nonneg _)))
    (div_nonneg (div_nonneg
      (mul_nonneg (fourierLipschitzConstant_nonneg k) D.bound_nonneg) hρ)
      (Nat.cast_nonneg _))

/-- Equality of strip cells gives the required real-test oscillation. -/
theorem realFourierOrbitMean_sub_le_of_stripLabel_eq
    (D : PisotSpectralData A β) (hβ : 1 < β)
    (k : Fin q → ℤ) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (r N : ℕ) (hN : 0 < N) (t x y : UnitAddTorus (Fin q))
    (hxy : stripLabel D hβ r t x = stripLabel D hβ r t y) :
    |realFourierOrbitMean A k c N x - realFourierOrbitMean A k c N y| ≤
      stripFourierError D k r N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbase := realFourierOrbitMean_lift_sub_le A k c hc N hN
    (stripPointLift t x) (stripPointLift t y)
  rw [torusQuotient_stripPointLift, torusQuotient_stripPointLift] at hbase
  have hsum : (∑ n ∈ range N,
      ‖realMatrixOrbit A (stripPointLift t x) n -
        realMatrixOrbit A (stripPointLift t y) n‖) ≤
      (N : ℝ) * ((β ^ r)⁻¹ * β ^ N * ‖D.eigenvector‖) + D.bound / (1 - D.rho) := by
    apply (Finset.sum_le_sum (fun n _ => stripLabel_orbit_dist_le D hβ r t x y hxy n)).trans
    exact stripOrbitError_sum_window_le D hβ r N
  apply hbase.trans
  calc
    _ ≤ (fourierLipschitzConstant k / (N : ℝ)) *
        ((N : ℝ) * ((β ^ r)⁻¹ * β ^ N * ‖D.eigenvector‖) + D.bound / (1 - D.rho)) :=
      mul_le_mul_of_nonneg_left hsum
        (div_nonneg (fourierLipschitzConstant_nonneg k) hNr.le)
    _ = stripFourierError D k r N := by
      unfold stripFourierError
      field_simp [hNr.ne', (sub_pos.mpr D.rho_lt_one).ne']
      <;> ring

/-- The finite test on the selected representatives. -/
def stripFourierTest (D : PisotSpectralData A β) (hβ : 1 < β)
    (k : Fin q → ℤ) (c : ℂ) (r N : ℕ) (t : UnitAddTorus (Fin q))
    (a : Fin (stripAlphabetSize D r)) : ℝ :=
  realFourierOrbitMean A k c N (observationRepresentative (stripLabel D hβ r t) a)

theorem stripFourierTest_abs_le_one (D : PisotSpectralData A β) (hβ : 1 < β)
    (k : Fin q → ℤ) (c : ℂ) (hc : ‖c‖ ≤ 1) (r N : ℕ)
    (t : UnitAddTorus (Fin q)) (a : Fin (stripAlphabetSize D r)) :
    |stripFourierTest D hβ k c r N t a| ≤ 1 :=
  realFourierOrbitMean_abs_le_one A k c hc N _

theorem stripFourierTest_approx (D : PisotSpectralData A β) (hβ : 1 < β)
    (k : Fin q → ℤ) (c : ℂ) (hc : ‖c‖ ≤ 1) (r N : ℕ) (hN : 0 < N)
    (t x : UnitAddTorus (Fin q)) :
    |realFourierOrbitMean A k c N x -
      stripFourierTest D hβ k c r N t (stripLabel D hβ r t x)| ≤
        stripFourierError D k r N := by
  apply realFourierOrbitMean_sub_le_of_stripLabel_eq D hβ k c hc r N hN t x
  exact (observationRepresentative_spec (stripLabel D hβ r t) x).symm

end LambertDigits.Entropy

#print axioms LambertDigits.Entropy.observationRepresentative_spec
#print axioms LambertDigits.Entropy.realFourierOrbitMean_sub_le_of_stripLabel_eq
#print axioms LambertDigits.Entropy.stripFourierTest_approx
