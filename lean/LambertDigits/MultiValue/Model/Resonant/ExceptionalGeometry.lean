import LambertDigits.MultiValue.Model.Resonant.Events
import LambertDigits.Normality.Divergence.ZeroFiniteExceptions

/-! # The intrinsic exceptional sets in the weighted argument

Only the exponent in a hit is weighted. Prime overflow, core-size
overflow, residual heights and their divisor-weight budgets are exactly
the previously proved quantities on the same active union.
-/

noncomputable section
open Finset Filter LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
open scoped Classical Topology BigOperators
namespace LambertDigits.MultiValue.Model.Resonant.ZeroWindow

def legacyWindow (f : ZeroWindow) : LambertDigits.Normality.Divergence.ZeroWindow :=
  ⟨f.L, f.L₀, f.Δ, f.w, f.z, f.S, f.cut⟩

abbrev middlePrimes {c R : ℕ} (f : ZeroWindow) (d : Data c R) : Finset ℕ :=
  f.legacyWindow.middlePrimes d.model
abbrev upperPrimes {c R : ℕ} (f : ZeroWindow) (d : Data c R) (X : ℕ) : Finset ℕ :=
  f.legacyWindow.upperPrimes d.model X
abbrev factorialTail {c R : ℕ} (f : ZeroWindow) (d : Data c R) (X : ℕ) : ℝ :=
  f.legacyWindow.factorialTail d.model X
abbrev rankinTail {c R : ℕ} (f : ZeroWindow) (d : Data c R) (η : ℝ) : ℝ :=
  f.legacyWindow.rankinTail d.model η

theorem factorialTail_nonneg {c R : ℕ} (f : ZeroWindow) (d : Data c R) (X : ℕ) :
    0 ≤ f.factorialTail d X := f.legacyWindow.factorialTail_nonneg d.model X
theorem rankinTail_nonneg {c R : ℕ} (f : ZeroWindow) (d : Data c R) (η : ℝ) :
    0 ≤ f.rankinTail d η := f.legacyWindow.rankinTail_nonneg d.model η

theorem upperActivePrimes_eq {c R : ℕ} (f : ZeroWindow) (d : Data c R)
    {m X : ℕ} (hm : 0 < m) (hmX : m ≤ X) :
    d.upperActivePrimes f.z m = (f.upperPrimes d X).filter (fun p => p ∣ m) :=
  f.legacyWindow.upperActivePrimes_eq d.model hm hmX

theorem activeCore_eq {c R : ℕ} (f : ZeroWindow) (d : Data c R)
    {m : ℕ} (hm : 0 < m) :
    d.activeCore f.w f.z m = primeProduct ((f.middlePrimes d).filter (fun p => p ∣ m)) :=
  f.legacyWindow.activeCore_eq d.model hm

theorem upper_count_le {c R : ℕ} (f : ZeroWindow) (d : Data c R) (X : ℕ) :
    (((Ioc 0 X).filter (fun m => f.Δ < d.upperActiveCount f.z m)).card : ℝ) ≤
      (X : ℝ) * f.factorialTail d X :=
  f.legacyWindow.upper_count_le d.model X

theorem core_count_le {c R X : ℕ} (f : ZeroWindow) (d : Data c R) (hX : 0 < X)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    (((Ioc 0 X).filter (fun m => f.cut < (d.activeCore f.w f.z m : ℝ))).card : ℝ) ≤
      (X : ℝ) * f.rankinTail d η :=
  f.legacyWindow.core_count_le d.model hX hη hcut

/-- the exact intrinsic bad-integer budget is
unchanged when active exponents acquire class-dependent weights.
-/
theorem bad_integer_count_le {c R X : ℕ} (f : ZeroWindow) (d : Data c R) (hX : 0 < X)
    {η : ℝ} (hη : 0 ≤ η) (hcut : 0 < f.cut) :
    (((Ioc 0 X).filter (fun m => ¬(d.upperActiveCount f.z m ≤ f.Δ ∧
      (d.activeCore f.w f.z m : ℝ) ≤ f.cut))).card : ℝ) ≤
      (X : ℝ) * (f.factorialTail d X + f.rankinTail d η) :=
  f.legacyWindow.bad_integer_count_le d.model hX hη hcut

theorem one_le_heightMeanBound {c R : ℕ} (f : ZeroWindow) (d : Data c R) :
    1 ≤ d.residueHeightMeanBound :=
  f.legacyWindow.one_le_heightMeanBound d.model d.base_ge_two

end LambertDigits.MultiValue.Model.Resonant.ZeroWindow
