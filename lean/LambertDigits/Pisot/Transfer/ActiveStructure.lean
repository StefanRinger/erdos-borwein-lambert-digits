import LambertDigits.Pisot.Transfer.ActiveSource
import LambertDigits.Pisot.Transfer.ActiveRemainder

/-!
# Literal signed row offsets and the small-prime correction

The offset is attached to the source residue and is valid for negative
as well as positive coefficient shifts. Small-prime divisibility is
expressed in the integers, so no artificial positivity of the residue
representative is required.
-/

noncomputable section
open Finset LambertDigits.Foundations.Entropy
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def activeRowsOffset (d s : ℕ) (j : ℤ) : ℤ :=
  (candidatesOffset d s 0 : ℤ) + (d : ℤ) * j

def activeRowsValue (d n : ℕ) (j : ℤ) : ℤ :=
  (Roughness.ceilIndex d n : ℤ) + j

theorem active_rows_offset_source_identity {D d n s : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hns : Nat.ModEq (frameworkModulus D) n s) (j : ℤ) :
    (n : ℤ) + activeRowsOffset d s j = (d : ℤ) * activeRowsValue d n j := by
  have h := candidates_offset_source_identity hd hdD hns 0
  simp only [Nat.add_zero] at h
  have hz : (n : ℤ) + (candidatesOffset d s 0 : ℤ) =
      (d : ℤ) * (Roughness.ceilIndex d n : ℤ) := by exact_mod_cast h
  dsimp [activeRowsOffset, activeRowsValue]
  nlinarith

theorem active_rows_value_mod_eq {D d n s : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hns : Nat.ModEq (frameworkModulus D) n s) (j : ℤ) :
    Int.ModEq ((frameworkModulus D / d : ℕ) : ℤ)
      (activeRowsValue d n j) (activeRowsValue d s j) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd, hdD⟩)) _
  have hnat : Nat.ModEq (frameworkModulus D / d)
      (Roughness.ceilIndex d n) (Roughness.ceilIndex d s) := by
    simpa only [Nat.add_zero] using cofactor_progression hd hdQ hns
      (candidates_offset_source_identity hd hdD hns 0) (candidates_offset_add hd s 0)
  exact (Int.natCast_modEq_iff.mpr hnat).add_right j

theorem active_rows_value_small_prime_division {D d n s p : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hns : Nat.ModEq (frameworkModulus D) n s)
    (hp : p.Prime) (hpD : p ≤ D) (j : ℤ) :
    (p : ℤ) ∣ activeRowsValue d n j ↔ (p : ℤ) ∣ activeRowsValue d s j := by
  have hdiv : (p : ℤ) ∣ ((frameworkModulus D / d : ℕ) : ℤ) := by
    exact_mod_cast prime_dvd_framework_quotient hd hdD hp hpD
  exact (Int.ModEq.of_dvd hdiv (active_rows_value_mod_eq hd hdD hns j)).dvd_iff

def smallPrimeSumInt (f : ℕ → ℤ) (D : ℕ) (z : ℤ) : ℤ :=
  ∑ p ∈ D.primesLE, if (p : ℤ) ∣ z then f p else 0

def activeGamma (f : ℕ → ℤ) (D d s : ℕ) (j : ℤ) : ℤ :=
  smallPrimeSumInt f D (activeRowsValue d s j)

theorem active_gamma_at_source (f : ℕ → ℤ) {D d n s : ℕ}
    (hd : 0 < d) (hdD : d ≤ D) (hns : Nat.ModEq (frameworkModulus D) n s) (j : ℤ) :
    smallPrimeSumInt f D (activeRowsValue d n j) = activeGamma f D d s j := by
  apply sum_congr rfl
  intro p hp
  have hp' := Nat.mem_primesLE.mp hp
  simp only [active_rows_value_small_prime_division hd hdD hns hp'.2 hp'.1 j]

theorem active_rows_offset_mem {f : ℕ → ℤ} {c Y : ℝ} {d s : ℕ}
    (hd : 0 < d) (hdD : d ≤ activeD f Y) (j : ℤ)
    (hjlo : -(activeH f c Y : ℤ) ≤ j)
    (hjhi : j ≤ (activeEll f Y + activeH f c Y : ℕ)) :
    activeRowsOffset d s j ∈ activeShifts f c Y := by
  have ht : (candidatesOffset d s 0 : ℤ) < d := by
    exact_mod_cast (by simpa using candidates_offset_lt hd s 0)
  have ht0 : (0 : ℤ) ≤ (candidatesOffset d s 0 : ℤ) := Int.natCast_nonneg _
  have hdR : (d : ℤ) ≤ activeD f Y := by exact_mod_cast hdD
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have hH0 : (0 : ℤ) ≤ activeH f c Y := Int.natCast_nonneg _
  have hL0 : (0 : ℤ) ≤ (activeEll f Y : ℤ) + activeH f c Y + 1 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hjlo hd0
  have hhi := mul_le_mul_of_nonneg_left hjhi hd0
  have hHD := mul_le_mul_of_nonneg_right hdR hH0
  have hLD := mul_le_mul_of_nonneg_right hdR hL0
  simp only [activeShifts, mem_Icc, activeRowsOffset, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at *
  constructor <;> nlinarith

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.active_rows_offset_source_identity
#print axioms LambertDigits.Pisot.Transfer.active_gamma_at_source
#print axioms LambertDigits.Pisot.Transfer.active_rows_offset_mem
