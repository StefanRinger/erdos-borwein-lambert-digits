import LambertDigits.Primes.ShortSums.KusminPhase
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# First derivative test for logarithmic phases above the height

The result holds precisely in the range `N ≥ t`, for which the
Vinogradov short-sum contract supplies no input.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem log_one_add_inv_bounds {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (1 + 1 / x) ∧ Real.log (1 + 1 / x) ≤ 1 / x := by
  have harg : 0 < 1 + 1 / x := by positivity
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos harg
    have heq : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by
      field_simp
      <;> ring
    rwa [heq] at h
  · have h := Real.log_le_sub_one_of_pos harg
    linarith

theorem log_one_add_inv_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (1 + 1 / y) ≤ Real.log (1 + 1 / x) := by
  have hy : 0 < y := hx.trans_le hxy
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (one_div_le_one_div_of_le hx hxy)

theorem log_step_eq {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) = Real.log x + Real.log (1 + 1 / x) := by
  rw [← Real.log_mul hx.ne' (by positivity : 1 + 1 / x ≠ 0)]
  congr 1
  field_simp

/-- Uniform short-interval bound above the height. It complements
the Vinogradov input, whose quantifiers allow only `N ≤ |t|`. -/
theorem logarithmic_sum_large_indices
    (N R : ℕ) (u t : ℝ) (hN : 3 ≤ N) (hNR : N ≤ R) (hR : R ≤ 2 * N)
    (hu : 0 < u) (hu₁ : u ≤ 1) (ht : 0 < t) (htN : t ≤ (N : ℝ)) :
    ‖∑ n ∈ Ioc N R,
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log ((n : ℝ) + u) : ℂ))‖
      ≤ 48 * (N : ℝ) / t := by
  let x : ℕ → ℝ := fun i => (N : ℝ) + 1 + (i : ℝ) + u
  let θ : ℕ → ℝ := fun i => t * Real.log (1 + 1 / x i)
  let z : ℕ → ℂ := fun i => Complex.exp (Complex.I * ((-t * Real.log (x i) : ℝ) : ℂ))
  let δ : ℝ := t / (3 * (N : ℝ))
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hx (i : ℕ) : 0 < x i := by
    dsimp [x]
    positivity
  have hxN (i : ℕ) : (N : ℝ) ≤ x i := by
    dsimp [x]
    linarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]
  have hxup (i : ℕ) (hi : i ≤ R - N) : x i + 1 ≤ 3 * (N : ℝ) := by
    have hni : N + i ≤ 2 * N := by omega
    have hni' : (N : ℝ) + (i : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hni
    dsimp [x]
    linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hθup (i : ℕ) : θ i ≤ t / (N : ℝ) := by
    calc
      θ i ≤ t * (1 / x i) :=
        mul_le_mul_of_nonneg_left (log_one_add_inv_bounds (hx i)).2 ht.le
      _ ≤ t * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hNpos (hxN i)) ht.le
      _ = t / (N : ℝ) := by ring
  have hθlo (i : ℕ) (hi : i ≤ R - N) : δ ≤ θ i := by
    calc
      δ = t * (1 / (3 * (N : ℝ))) := by dsimp [δ]; ring
      _ ≤ t * (1 / (x i + 1)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity : 0 < x i + 1) (hxup i hi)) ht.le
      _ ≤ θ i := mul_le_mul_of_nonneg_left (log_one_add_inv_bounds (hx i)).1 ht.le
  have hθhi (i : ℕ) (_hi : i ≤ R - N) : θ i ≤ 1 :=
    (hθup i).trans ((div_le_one hNpos).mpr htN)
  have hmono (i : ℕ) (_hi : i < R - N) : θ (i + 1) ≤ θ i := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply log_one_add_inv_antitone (hx i)
    dsimp [x]
    push_cast
    linarith
  have hstep (i : ℕ) (_hi : i < R - N) : z (i + 1) = z i *
      Complex.exp (Complex.I * ((-θ i : ℝ) : ℂ)) := by
    have hxi : x (i + 1) = x i + 1 := by dsimp [x]; push_cast; ring
    dsimp [z, θ]
    rw [hxi, log_step_eq (hx i), ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz (i : ℕ) (_hi : i ≤ R - N) : ‖z i‖ ≤ 1 := by
    dsimp [z]
    rw [Complex.norm_exp_I_mul_ofReal]
  have h := norm_sum_range_le_of_antitone_phase z θ (R - N) hδ hz hstep hθlo hθhi hmono
  have hbudget : 4 / δ + 4 * θ 0 / δ ^ (2 : ℕ) ≤ 48 * (N : ℝ) / t := by
    calc
      4 / δ + 4 * θ 0 / δ ^ (2 : ℕ)
        ≤ 4 / δ + 4 * (t / (N : ℝ)) / δ ^ (2 : ℕ) := by
          exact add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hθup 0) (by norm_num)) (sq_nonneg δ))
      _ = 48 * (N : ℝ) / t := by
        dsimp [δ]
        field_simp
        <;> ring
  have hsum : (∑ n ∈ Ioc N R,
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log ((n : ℝ) + u) : ℂ))) =
        ∑ i ∈ range (R - N), z i := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_add_right]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [z, x]
    push_cast
    congr 1
    ring
  rw [hsum]
  exact h.trans hbudget

#print axioms log_one_add_inv_bounds
#print axioms logarithmic_sum_large_indices

end LambertDigits.Primes.ShortSums
