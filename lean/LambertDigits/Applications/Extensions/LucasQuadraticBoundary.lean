

import LambertDigits.Applications.Extensions.LucasGreedyBase

/-!
# Stability to the right of a terminating greedy expansion

The positive-norm quadratic endpoint orbit stays away from zero. A direct
floor-function argument then controls the gap from a terminating point to
every digit boundary. No replacement digit coding or general admissibility
assumption is used.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois
namespace PositiveQuadratic

variable {β : ℝ}

theorem endpoint_orbit_lower {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹) (n : ℕ) :
    β⁻¹ ≤
      (betaMap β)^[n] 1 := by
  let q := β⁻¹
  have hβ0 : 0 < β := by linarith
  have hq0 : 0 < q := inv_pos.mpr hβ0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hbq : β * q = 1 := mul_inv_cancel₀ (ne_of_gt hβ0)
  have hrel : β = (k : ℝ) - q := by
    have hh := hconj
    change (k : ℝ) - β = q at hh
    linarith
  have hqhalf : 2 * q < 1 := by
    have hh := mul_lt_mul_of_pos_right hβ2 hq0
    rw [hbq] at hh
    exact hh
  have hf : ⌊β⌋ = k - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hfirst : betaMap β 1 = 1 - q := by
    simp only [betaMap, mul_one, Int.fract, hf, Int.cast_sub, Int.cast_one]
    linarith
  have hfixed : betaMap β (1 - q) = 1 - q := by
    change Int.fract (β * (1 - q)) = 1 - q
    have hh : β * (1 - q) = ((k - 2 : ℤ) : ℝ) + (1 - q) := by
      push_cast
      nlinarith
    rw [hh, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have horbit (j : ℕ) : (betaMap β)^[j + 1] 1 = 1 - q := by
    induction j with
    | zero => simpa using hfirst
    | succ j ih => rw [Function.iterate_succ_apply', ih, hfixed]
  cases n with
  | zero => simpa only [Function.iterate_zero, id_eq] using hq1.le
  | succ n =>
    change q ≤ (betaMap β)^[n + 1] 1
    rw [horbit]
    linarith

/-- A zero at a terminating position survives every sufficiently small
nonnegative tail. Indices here are zero-based, as in fullGreedyDigits. -/
theorem zero_digit_of_terminating_prefix {k : ℤ} (hβ2 : 2 < β) (hconj : (k : ℝ) - β = β⁻¹)
    {y δ : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (hδ0 : 0 ≤ δ)
    (n : ℕ) (hterm : (betaMap β)^[n] y = 0)
    (hδ : δ < 1 / β ^ (n + 1)) :
    greedyDigit β (y + δ) n = 0 := by
  have hβ : 1 < β := by linarith
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hδ' : δ < β⁻¹ / β ^ n := by
    simpa only [pow_succ, one_div, mul_inv_rev, div_eq_mul_inv, one_mul] using hδ
  have hiter := terminating_greedy_tail hβ (inv_pos.mpr hβ0)
    (endpoint_orbit_lower hβ2 hconj) hy hδ0 n hterm hδ'
  change ⌊β * ((betaMap β)^[n] (y + δ))⌋₊ = 0
  rw [hiter]
  apply Nat.floor_eq_zero.mpr
  have hs := (lt_div_iff₀ (pow_pos hβ0 (n + 1))).mp hδ
  rw [pow_succ] at hs
  nlinarith

end PositiveQuadratic
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.PositiveQuadratic.zero_digit_of_terminating_prefix
