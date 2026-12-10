import LambertDigits.Additive.Model.TMomentElementary
import LambertDigits.Additive.Model.TArithmetic
import LambertDigits.Pairs.EqualValues.Endpoints

/-!
# The second moment on T, without a correlation import

The existing established EPS bound is applied to the Omega fibers.
T-domination and the finite comparisons transfer this moment to the
restricted fibers of every function in the class.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- The unconditional quadratic Omega moment from the existing EPS proof. -/
theorem Hplus_second_moment_eventually :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (∑ m ∈ Icc 1 N, (LambertDigits.Arithmetic.Model.Hplus m : ℝ) ^ 2) ≤ C * N :=
  Hplus_second_moment_of_EPS LambertDigits.Pairs.EqualValues.epsLinear

/-- Finite T-moment comparison, including w(4)=0. -/
theorem HT_second_moment_le {w : ℕ → ℕ} (hw : Class w) (N : ℕ) :
    (∑ m ∈ Icc 1 N, (HT w m : ℝ) ^ 2) ≤
      4 * ∑ j ∈ Icc 1 (N + 1), (LambertDigits.Arithmetic.Model.Hplus j : ℝ) ^ 2 :=
  dominated_Hplus_second_moment_le (HT w) (w 4) N
    (fun m _ => HT_le_Hplus_add_shift hw m)

/-- Linear second moment of the T-fibers for every function in the class. -/
theorem HT_second_moment_eventually {w : ℕ → ℕ} (hw : Class w) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (∑ m ∈ Icc 1 N, (HT w m : ℝ) ^ 2) ≤ C * N :=
  dominated_Hplus_second_moment_eventually (HT w) (w 4)
    (HT_le_Hplus_add_shift hw) Hplus_second_moment_eventually

/-- The same moment at all sufficiently large real scales. -/
theorem HT_second_moment_real {w : ℕ → ℕ} (hw : Class w) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
      (∑ m ∈ Icc 1 ⌊x⌋₊, (HT w m : ℝ) ^ 2) ≤ C * x := by
  obtain ⟨C, hC, N0, hN0, hbound⟩ := HT_second_moment_eventually hw
  refine ⟨C, hC, (N0 : ℝ), by exact_mod_cast hN0, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N0).trans hx
  exact (hbound ⌊x⌋₊ (Nat.le_floor hx)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hC.le)

#print axioms Hplus_second_moment_eventually
#print axioms HT_second_moment_le
#print axioms HT_second_moment_eventually
#print axioms HT_second_moment_real

end LambertDigits.Additive.Model
