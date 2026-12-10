import LambertDigits.NumberFields.Galois.ResonanceField
import LambertDigits.NumberFields.Galois.ResonanceRates
import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityClosure

/-! # Kernel errors with a freely chosen positive reference volume

The physical field has r times as many cells as the source interval.
The normalized statements therefore cannot be connected by definitional
equality of the two cell counts. The denominator is explicit here.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.KernelNormalization
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The same S₂ estimate holds for an arbitrary nonnegative denominator. -/
theorem S2_denominator {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I m : ℕ) {N a M κ : ℝ}
    (hN : 0 ≤ N) (hK : F.Kbar / N ≤ κ)
    (hm : (m : ℝ) ≤ M) (hM : 0 ≤ M)
    (hI : (I : ℝ) / N ≤ 2) (hlog : 0 < Real.log (1 / a)) :
    F.s2Star I m a / N ≤ 2 * Real.sqrt a + 3 * M * κ / Real.log (1 / a) := by
  have hK0 : 0 ≤ F.Kbar / N := div_nonneg F.Kbar_nonneg hN
  have hfirst := mul_le_mul_of_nonneg_right hI (Real.sqrt_nonneg a)
  have hsecond := mul_le_mul hm hK hK0 hM
  have hsecond' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsecond (by norm_num : (0 : ℝ) ≤ 3)) hlog.le
  calc
    _ = ((I : ℝ) / N) * Real.sqrt a + 3 * ((m : ℝ) * (F.Kbar / N)) /
        Real.log (1 / a) := by unfold ReadField.s2Star; ring
    _ ≤ _ := add_le_add hfirst (by simpa only [mul_assoc] using hsecond')

/-- Explicit normalized error in the lower collision contract. -/
theorem collision_penalty {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) (I degree : ℕ) {N A χ : ℝ}
    (hN : 0 < N) (hA : 0 ≤ A) (hχ : 0 ≤ χ)
    (hI : (I : ℝ) / N ≤ 2) (hK : (degree : ℝ) * F.Kbar / N ≤ χ) :
    (2 * ((degree : ℝ) * F.Kbar +
      2 * Real.sqrt ((degree : ℝ) * A * I * F.Kbar))) / N ≤
        2 * χ + 4 * Real.sqrt (2 * A * χ) := by
  have hII : (I : ℝ) ≤ 2 * N := (div_le_iff₀ hN).mp hI
  have hKK : (degree : ℝ) * F.Kbar ≤ χ * N := (div_le_iff₀ hN).mp hK
  have hp := mul_le_mul hKK hII (Nat.cast_nonneg I)
    (mul_nonneg hχ hN.le)
  have hpA := mul_le_mul_of_nonneg_left hp hA
  have hnum : (degree : ℝ) * A * I * F.Kbar ≤ (2 * A * χ) * N ^ 2 := by
    nlinarith [hpA]
  have hs := Real.sqrt_le_sqrt hnum
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * A * χ), Real.sqrt_sq hN.le] at hs
  have hs' := (div_le_iff₀ hN).mpr hs
  calc
    _ = 2 * ((degree : ℝ) * F.Kbar / N) +
        4 * (Real.sqrt ((degree : ℝ) * A * I * F.Kbar) / N) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
      (mul_le_mul_of_nonneg_left hs' (by norm_num))

/-- The actual budget inequality requires no identification of cell types. -/
theorem budget_denominator {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) {C : ℕ} {Y η A N : ℝ}
    (hA : 0 ≤ A) (hη : 0 < η) (hN : 0 < N)
    (hk : (LambertDigits.Additive.Model.TameModel.k C Y : ℝ) / N ≤ 6 / η)
    (hdichte : divisorDensity (D Y) ≤ A * rhoMajorant Y)
    (hbudget : F.Kbar ≤ 2 * LambertDigits.Additive.Model.TameModel.k C Y *
      divisorDensity (D Y) * Real.log (w Y + 1)) :
    F.Kbar / N ≤ normBudget A η Y := by
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdichte
      (by positivity : 0 ≤ 2 * (LambertDigits.Additive.Model.TameModel.k C Y : ℝ))) (log_w_nonneg Y)
  have hnorm := div_le_div_of_nonneg_right (hbudget.trans hstep) hN.le
  have hcoef : 0 ≤ 2 * A * rhoMajorant Y * Real.log (w Y + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (rho_majorant_nonneg Y)) (log_w_nonneg Y)
  calc
    _ ≤ (2 * (LambertDigits.Additive.Model.TameModel.k C Y : ℝ) * (A * rhoMajorant Y) *
        Real.log (w Y + 1)) / N := hnorm
    _ = ((LambertDigits.Additive.Model.TameModel.k C Y : ℝ) / N) *
        (2 * A * rhoMajorant Y * Real.log (w Y + 1)) := by ring
    _ ≤ (6 / η) * (2 * A * rhoMajorant Y * Real.log (w Y + 1)) :=
      mul_le_mul_of_nonneg_right hk hcoef
    _ = normBudget A η Y := by unfold normBudget; ring

/-- Exceptional zero-valuation constants contribute only a fixed factor. -/
theorem degree_bound (E₀ C : ℕ) (Y : ℝ) :
    ((2 * (E₀ + C * smallBudget Y) + 1 : ℕ) : ℝ) ≤
      ((2 * E₀ + C + 1 : ℕ) : ℝ) * (2 * B1 Y + 1) := by
  have hfloor := Nat.floor_le (show 0 ≤ B1 Y from sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
  simp only [smallBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  nlinarith [sq_nonneg (nu Y), Nat.cast_nonneg (α := ℝ) E₀, Nat.cast_nonneg (α := ℝ) C]

#print axioms S2_denominator
#print axioms collision_penalty
#print axioms budget_denominator
#print axioms degree_bound
end LambertDigits.NumberFields.Galois.KernelNormalization
