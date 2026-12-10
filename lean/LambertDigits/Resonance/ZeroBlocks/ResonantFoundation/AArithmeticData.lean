import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ABufferFamilies
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.BArithmeticData
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AProfileAveraging

/-!
# Literal AP data for the general resonant profile

The small profile is the capped arithmetic residue profile, including the
zero representative.  On the explicit regularity event its exponent,
remainder and height agree with the actual shifted integer profile.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def aSmallRemainder (G e : ℕ → ℕ) (T a j : ℕ) : ℕ :=
  cappedSmallRemainder G T e (a + j)

def aSmallExponent (e : ℕ → ℕ) (r T a j : ℕ) : ℕ :=
  cappedSmallExponent r T e (a + j)

def aSmallHeight (G e : ℕ → ℕ) (c T a j : ℕ) : ℕ :=
  cappedSmallHeight G c T e (a + j)

noncomputable def aAPData (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J T z cap : ℕ) (cut : ℝ) (hJT : J ≤ T) : ArithmeticSieveData :=
  apSieveData N Q a hQ hN (Ioc 0 J) (middleWindow T z)
    (fun _ => aCoreFamily (middleWindow T z) cap cut)
    (fun _p hp => middleWindow_prime hp)
    (fun _j _hj _d hd => (mem_aCoreFamily.mp hd).1)
    (fun _p hp i hi j hj => by
      have hi' := mem_Ioc.mp hi
      have hj' := mem_Ioc.mp hj
      have hT := (mem_Ioc.mp (mem_filter.mp hp).1).1
      omega)

theorem aSmallRemainder_le_height (G e : ℕ → ℕ) {c : ℕ} (hc : 1 < c) (T a j : ℕ) :
    aSmallRemainder G e T a j ≤ c ^ aSmallHeight G e c T a j := by
  exact (le_max_right 1 _).trans (Nat.le_pow_clog hc _)

theorem aAPData_actual_core (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J T z cap : ℕ) (cut : ℝ) (hJT : J ≤ T) (e : ℕ → ℕ) :
    let D := aAPData N Q a hQ hN J T z cap cut hJT
    ∀ n ∈ D.sample, bRegular T e (Ioc 0 J) n → ∀ j ∈ D.shifts,
      D.core n j = some (middleFactors (n + j) T z) := by
  dsimp only
  intro n hn hreg j hj
  have hnAP : n ∈ apClass N Q a := hn
  have hnint := mem_Ioc.mp (mem_filter.mp hnAP).1
  exact exactCore_middle_eq (by omega) (hreg j hj).1

theorem aAPData_profile (G e : ℕ → ℕ) (c r : ℕ) (hG : G 1 = c ^ r)
    (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J T z cap : ℕ) (cut : ℝ) (hJT : J ≤ T)
    (hmodulus : SmallPrimeModulus T e Q) (hTz : T ≤ z) :
    let D := aAPData N Q a hQ hN J T z cap cut hJT
    ∀ n ∈ D.sample, bRegular T e (Ioc 0 J) n → ∀ j ∈ D.shifts,
      profileProduct G (n + j) = aSmallRemainder G e T a j *
        c ^ (aSmallExponent e r T a j + r * (middleFactors (n + j) T z).card +
          r * (farFactors (n + j) z).card) := by
  dsimp only
  intro n hn hreg j hj
  have hnAP : n ∈ apClass N Q a := hn
  have hnint := mem_Ioc.mp (mem_filter.mp hnAP).1
  have hmod : Nat.ModEq Q n a := (mem_filter.mp hnAP).2
  have hnj : n + j ≠ 0 := by omega
  have hjreg := hreg j hj
  have hp := small_profile_const_on_progression G c r hnj hmodulus hmod hjreg.2
  have hs := profile_split G c r (n + j) T z hG hTz hjreg.1
  rw [hp.1, hp.2.1] at hs
  exact hs

theorem aAPData_small_profiles_actual (G e : ℕ → ℕ) (c r : ℕ)
    (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J T z cap : ℕ) (cut : ℝ) (hJT : J ≤ T)
    (hmodulus : SmallPrimeModulus T e Q) :
    let D := aAPData N Q a hQ hN J T z cap cut hJT
    ∀ n ∈ D.sample, bRegular T e (Ioc 0 J) n → ∀ j ∈ D.shifts,
      smallRemainder G (n + j) T = aSmallRemainder G e T a j ∧
        smallExponent r (n + j) T = aSmallExponent e r T a j ∧
        smallHeight G c (n + j) T = aSmallHeight G e c T a j := by
  dsimp only
  intro n hn hreg j hj
  have hnAP : n ∈ apClass N Q a := hn
  have hnint := mem_Ioc.mp (mem_filter.mp hnAP).1
  exact small_profile_const_on_progression G c r (by omega) hmodulus
    (mem_filter.mp hnAP).2 (hreg j hj).2

end LambertDigits.Digits.Foundation.Resonant
