import LambertDigits.Primes.Shifted.CofactorCounting
import LambertDigits.Primes.Shifted.LowReciprocalMoment

/-! # The second class with a divisor above the square root

`lem:ew`: here the supported factor is counted first. This avoids
applying a truncated mean outside its proved range.
-/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: the large-divisor case, enlarged to a condition on its small cofactor.
-/
def largeCofactorClass (S : Set ℕ) (X : ℕ) (z : ℝ) : Finset ℕ :=
  divisorCofactorClass {m | m ≤ Nat.sqrt X ∧
    (cardFactors m : ℝ) ≤ z * Real.log (Real.log (X : ℝ))} X 0 (fun _ a => a ∈ S)

/-- A lower logarithmic bound for the actual integer quotient. -/
theorem quotient_log_lower {X m : ℕ} (hX : 16 ≤ X) (hm : 1 ≤ m) (hmX : m ≤ Nat.sqrt X) :
    2 ≤ X / m ∧ Real.log (X : ℝ) ≤ 4 * Real.log ((X / m : ℕ) : ℝ) := by
  have hs : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by norm_num; exact hX)
  have hq : Nat.sqrt X ≤ X / m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
      ((Nat.mul_le_mul_left (Nat.sqrt X) hmX).trans (Nat.sqrt_le X))
  refine ⟨by omega, ?_⟩
  have hsquare : Nat.sqrt X + 1 ≤ Nat.sqrt X ^ 2 := by nlinarith
  have hpow : X ≤ (X / m) ^ 4 := by
    calc
      X ≤ (Nat.sqrt X + 1) ^ 2 := (Nat.lt_succ_sqrt' X).le
      _ ≤ (Nat.sqrt X ^ 2) ^ 2 := Nat.pow_le_pow_left hsquare 2
      _ = Nat.sqrt X ^ 4 := by ring
      _ ≤ (X / m) ^ 4 := Nat.pow_le_pow_left hq 4
  have hh : Real.log (X : ℝ) ≤ Real.log (((X / m) ^ 4 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hpow)
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hh

/-- `lem:ew`: the large-divisor portion of the second class has a uniform logarithmic rate.
-/
theorem largeCofactorClass_log_bound {S : Set ℕ} (hS : HasLogCountingBound S)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      ((largeCofactorClass S X z).card : ℝ) ≤
        C * (X : ℝ) * (Real.log (X : ℝ)) ^ (-omegaRate z) := by
  obtain ⟨C₁, hC₁, hcountS⟩ := hS
  obtain ⟨C₂, hC₂, hrecip⟩ := exists_low_reciprocal_log_moment hz0 hz1
  refine ⟨4 * C₁ * C₂, by positivity, ?_⟩
  intro X hX
  let A := (Ioc 0 X).filter (fun m => m ≤ Nat.sqrt X ∧
    (cardFactors m : ℝ) ≤ z * Real.log (Real.log (X : ℝ)))
  have hlX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hcount : ((largeCofactorClass S X z).card : ℝ) ≤
      ∑ m ∈ A, (((Icc 1 (X / m)).filter (fun a => a ∈ S)).card : ℝ) := by
    dsimp only [largeCofactorClass, A]
    have hn := divisorCofactorClass_card_le {m | m ≤ Nat.sqrt X ∧
      (cardFactors m : ℝ) ≤ z * Real.log (Real.log (X : ℝ))} X 0 (fun _ a => a ∈ S)
    simp only [Set.mem_setOf_eq] at hn
    exact_mod_cast hn
  have hterm (m : ℕ) (hm : m ∈ A) :
      (((Icc 1 (X / m)).filter (fun a => a ∈ S)).card : ℝ) ≤
        (4 * C₁ * (X : ℝ) / Real.log X) * (1 / (m : ℝ)) := by
    obtain ⟨hmI, hms, hmΩ⟩ := mem_filter.mp hm
    have hm0 : 0 < m := (mem_Ioc.mp hmI).1
    obtain ⟨hQ, hlog⟩ := quotient_log_lower hX hm0 hms
    have hlQ : 0 < Real.log ((X / m : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X / m by omega))
    have hinv : (1 : ℝ) / Real.log ((X / m : ℕ) : ℝ) ≤ 4 / Real.log X :=
      (div_le_div_iff₀ hlQ hlX).mpr (by nlinarith)
    have hfloor : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := Nat.cast_div_le
    calc
      _ ≤ C₁ * ((X / m : ℕ) : ℝ) / Real.log ((X / m : ℕ) : ℝ) := hcountS _ hQ
      _ ≤ C₁ * ((X : ℝ) / m) / Real.log ((X / m : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hC₁.le) hlQ.le
      _ = (C₁ * ((X : ℝ) / m)) * (1 / Real.log ((X / m : ℕ) : ℝ)) := by ring
      _ ≤ (C₁ * ((X : ℝ) / m)) * (4 / Real.log X) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hsum : (∑ m ∈ A, (1 : ℝ) / m) ≤
      C₂ * (Real.log (X : ℝ)) ^ (1 - omegaRate z) := by
    refine (sum_le_sum_of_subset_of_nonneg (s := A)
      (t := (Icc 1 X).filter (fun m =>
        (cardFactors m : ℝ) ≤ z * Real.log (Real.log (X : ℝ)))) ?_ ?_).trans (hrecip X (by omega))
    · intro m hm
      obtain ⟨hmI, hms, hmΩ⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ioc.mp hmI).1, (mem_Ioc.mp hmI).2⟩, hmΩ⟩
    · intro m hm hm'; positivity
  have hh := hcount.trans (sum_le_sum hterm)
  rw [← mul_sum] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hid : (4 * C₁ * (X : ℝ) / Real.log X) *
      (C₂ * (Real.log (X : ℝ)) ^ (1 - omegaRate z)) =
      (4 * C₁ * C₂) * (X : ℝ) * (Real.log (X : ℝ)) ^ (-omegaRate z) := by
    rw [show -omegaRate z = (1 - omegaRate z) - 1 by ring,
      Real.rpow_sub_one hlX.ne']
    ring
  exact hid ▸ hb

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.quotient_log_lower
#print axioms LambertDigits.Primes.Shifted.largeCofactorClass_log_bound
