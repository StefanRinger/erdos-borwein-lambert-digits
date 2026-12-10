import LambertDigits.Applications.Extensions.CarryPhaseTypeLabels
import LambertDigits.Applications.Extensions.CappedGeometricMoment
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The monotone majorant and the literal the corresponding statement constants.
-/

noncomputable section
open Finset Filter LambertDigits.Partial
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the monotone local
majorant equals one at valuations zero and one and the four-divisor
factor at every higher valuation. -/
def d4LocalMomentMajorant (v : ℕ) : ℝ :=
  if v ≤ 1 then 1 else Nat.multichoose 4 v

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the local majorant
has nonnegative values. -/
theorem d4LocalMomentMajorantNonnegative (v : ℕ) :
    0 ≤ d4LocalMomentMajorant v := by
  unfold d4LocalMomentMajorant
  split_ifs <;> positivity

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the true local
odd mark is bounded by the monotone majorant, including v=1. -/
theorem d4LocalUnitLeMajorant (v : ℕ) :
    (d4LocalUnit v : ℝ) ≤ d4LocalMomentMajorant v := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · norm_num [d4LocalUnit, d4LocalMomentMajorant]
  by_cases hvOne : v = 1
  · subst v
    rw [d4LocalUnitOne]
    norm_num [d4LocalMomentMajorant]
  · rw [d4LocalMomentMajorant, if_neg (by omega)]
    exact_mod_cast Nat.ordCompl_le (Nat.multichoose 4 v) 2

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the majorant,
unlike the true odd-part mark, is monotone. -/
theorem d4LocalMomentMajorantMonotone : Monotone d4LocalMomentMajorant := by
  apply monotone_nat_of_le_succ
  intro v
  rcases v with _ | v
  · norm_num [d4LocalMomentMajorant]
  rcases v with _ | v
  · norm_num [d4LocalMomentMajorant, Nat.multichoose]
  · simp only [d4LocalMomentMajorant, show ¬v + 1 + 1 ≤ 1 by omega,
      show ¬v + 1 + 1 + 1 ≤ 1 by omega, if_false]
    have h := Nat.le_add_left (Nat.multichoose 4 (v + 1 + 1))
      (Nat.multichoose 3 (v + 1 + 1 + 1))
    rw [← Nat.multichoose_succ_succ 3 (v + 1 + 1)] at h
    exact_mod_cast h

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the majorant
differs from the full local factor only by three units at v=1. -/
theorem d4LocalMomentMajorantFormula (v : ℕ) :
    d4LocalMomentMajorant v = (Nat.multichoose 4 v : ℝ) -
      if v = 1 then 3 else 0 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · norm_num [d4LocalMomentMajorant]
  by_cases hvOne : v = 1
  · subst v
    norm_num [d4LocalMomentMajorant]
  · simp [d4LocalMomentMajorant, hvOne, show ¬v ≤ 1 by omega]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full
geometric expectation of the majorant is explicitly summable. -/
theorem d4LocalMomentMajorantHasSum {x : ℝ} (hx : 0 ≤ x) (hxOne : x < 1) :
    HasSum (fun v => d4LocalMomentMajorant v * x ^ v)
      (1 / (1 - x) ^ 4 - 3 * x) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hxOne
  have hchoose (v : ℕ) : Nat.multichoose 4 v = (v + 3).choose 3 := by
    rw [Nat.multichoose_eq, show 4 + v - 1 = v + 3 by omega]
    exact Nat.choose_symm_of_eq_add rfl
  have hbinom : HasSum (fun v : ℕ => (Nat.multichoose 4 v : ℝ) * x ^ v)
      (1 / (1 - x) ^ 4) := by
    simpa only [hchoose] using hasSum_choose_mul_geometric_of_norm_lt_one 3 hnorm
  have hsingle : HasSum (fun v : ℕ => if v = 1 then 3 * x else 0) (3 * x) :=
    hasSum_ite_eq 1 (3 * x)
  convert hbinom.sub hsingle using 1
  funext v
  rw [d4LocalMomentMajorantFormula]
  by_cases hv : v = 1 <;> simp [hv] <;> ring

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the literal
rational majorant for the local expected unit mark. -/
def d4LocalMomentBound (x : ℝ) : ℝ :=
  1 / (1 - x) ^ 3 - 3 * x * (1 - x)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), identification
of the full summable expectation with A(x). -/
theorem d4LocalMomentExpectation {x : ℝ} (hx : 0 ≤ x) (hxOne : x < 1) :
    (1 - x) * ∑' v, d4LocalMomentMajorant v * x ^ v = d4LocalMomentBound x := by
  rw [(d4LocalMomentMajorantHasSum hx hxOne).tsum_eq]
  unfold d4LocalMomentBound
  have hne : 1 - x ≠ 0 := (sub_pos.mpr hxOne).ne'
  field_simp [hne]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
finite cap has local first moment bounded by the full A(x). -/
theorem d4CappedLocalMomentLe {x : ℝ} (hx : 0 ≤ x) (hxOne : x < 1) (k : ℕ) :
    cappedGeometricMean x (fun v => (d4LocalUnit v : ℝ)) k ≤ d4LocalMomentBound x := by
  rw [← d4LocalMomentExpectation hx hxOne]
  exact cappedGeometricMeanLeFull hx hxOne.le d4LocalUnitLeMajorant
    d4LocalMomentMajorantMonotone (d4LocalMomentMajorantHasSum hx hxOne).summable k

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the exact local
majorant at the actual prime two is 29/4. -/
theorem d4LocalMomentBoundHalf : d4LocalMomentBound (1 / 2) = 29 / 4 := by
  norm_num [d4LocalMomentBound]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the uniform
quadratic majorant for every odd-prime local expected mark. -/
theorem d4LocalMomentBoundThird {x : ℝ} (hx : 0 ≤ x) (hxThird : x ≤ 1 / 3) :
    d4LocalMomentBound x ≤ 1 + (123 / 8) * x ^ 2 := by
  have hxOne : x < 1 := by linarith
  have hsub : 0 < 1 - x := sub_pos.mpr hxOne
  have hden : 0 < 8 * (1 - x) ^ 3 := by positivity
  have hfactor :
      8 * (1 - x) ^ 3 * ((1 + (123 / 8) * x ^ 2) - d4LocalMomentBound x) =
        x ^ 2 * (1 - 3 * x) * (33 * x ^ 2 - 80 * x + 51) := by
    unfold d4LocalMomentBound
    field_simp [hsub.ne']
    ring
  have hfirst : 0 ≤ 1 - 3 * x := by linarith
  have hlast : 0 ≤ 33 * x ^ 2 - 80 * x + 51 := by nlinarith [sq_nonneg x]
  have hnonneg : 0 ≤ x ^ 2 * (1 - 3 * x) * (33 * x ^ 2 - 80 * x + 51) :=
    mul_nonneg (mul_nonneg (sq_nonneg x) hfirst) hlast
  rw [← hfactor] at hnonneg
  have := nonneg_of_mul_nonneg_right hnonneg hden
  linarith

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the full
uniform first-moment constant before its numerical simplification. -/
def d4FullMomentConstant : ℝ := (29 / 4) * Real.exp (205 / 48)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the explicit
full-moment constant is strictly less than the literal value 1762. -/
theorem d4FullMomentConstantLt : d4FullMomentConstant < 1762 := by
  have hexp : Real.exp (205 / 48) < Real.exp 5 :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hpow : (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
  have heq : Real.exp 5 = (Real.exp 1) ^ 5 := by
    simpa using Real.exp_nat_mul 1 5
  rw [heq] at hexp
  unfold d4FullMomentConstant
  nlinarith

end LambertDigits.Applications.Extensions
