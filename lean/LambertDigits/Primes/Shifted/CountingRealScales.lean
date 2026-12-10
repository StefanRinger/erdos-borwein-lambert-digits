import LambertDigits.Primes.Shifted.Definitions

/-! # The real-scale logarithmic counting input

`lem:ew`: natural and real counting scales are interchangeable.
Only a fixed factor two is lost, and the counting sets are identical.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace LambertDigits.Primes.Shifted

def realSupportedCount (S : Set ℕ) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter (fun a => a∈S)).card

def HasRealLogCountingBound (S : Set ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤X →
    (realSupportedCount S X : ℝ) ≤ C*X/Real.log X

/-- The real statement immediately includes every natural cutoff. -/
theorem HasRealLogCountingBound.to_nat {S : Set ℕ}
    (hS : HasRealLogCountingBound S) : HasLogCountingBound S := by
  obtain ⟨C,hC,hb⟩ := hS
  refine ⟨C,hC,?_⟩
  intro X hX
  simpa only [realSupportedCount,Nat.floor_natCast] using hb X (by exact_mod_cast hX)

/-- Natural prefixes give all real prefixes above two. -/
theorem HasLogCountingBound.to_real {S : Set ℕ}
    (hS : HasLogCountingBound S) : HasRealLogCountingBound S := by
  obtain ⟨C,hC,hb⟩ := hS
  refine ⟨2*C,by positivity,?_⟩
  intro X hX
  have hN : 2≤⌊X⌋₊ := Nat.le_floor hX
  have hNr : (2 : ℝ)≤⌊X⌋₊ := by exact_mod_cast hN
  have hNX := Nat.floor_le (show 0≤X by linarith)
  have hfloor := Nat.lt_floor_add_one X
  have hsq : X≤(⌊X⌋₊ : ℝ)^2 := by nlinarith
  have hlN : 0<Real.log (⌊X⌋₊ : ℝ) := Real.log_pos (by linarith)
  have hlX : 0<Real.log X := Real.log_pos (by linarith)
  have hlog : Real.log X≤2*Real.log (⌊X⌋₊ : ℝ) := by
    have hh := Real.log_le_log (show 0<X by linarith) hsq
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  apply (hb ⌊X⌋₊ hN).trans
  apply (div_le_div_iff₀ hlN hlX).mpr
  calc
    C*(⌊X⌋₊ : ℝ)*Real.log X ≤ C*X*Real.log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNX hC.le) hlX.le
    _ ≤ (2*C*X)*Real.log (⌊X⌋₊ : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hlog (show 0≤C*X by positivity)
      nlinarith

theorem hasLogCountingBound_iff_real (S : Set ℕ) :
    HasLogCountingBound S ↔ HasRealLogCountingBound S :=
  ⟨HasLogCountingBound.to_real,HasRealLogCountingBound.to_nat⟩

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.HasRealLogCountingBound.to_nat
#print axioms LambertDigits.Primes.Shifted.HasLogCountingBound.to_real
#print axioms LambertDigits.Primes.Shifted.hasLogCountingBound_iff_real
