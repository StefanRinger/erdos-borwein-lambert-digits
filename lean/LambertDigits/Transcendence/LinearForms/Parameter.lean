import LambertDigits.Transcendence.LinearForms.Assumptions
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pure parameter arithmetic of the CW specialization

All constants are chosen before B. Rounding is handled through linear
comparisons between R and S. The conclusion needs neither an upper bound
on log B nor asymptotic notation.

Source of the method: Cijsouw--Waldschmidt 1977, the relevant section. The concrete coarse
parameter family and its reserves are specific specializations.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem cw_weight_one_le {B : ℝ} (hB : 2 ≤ B) : 1 ≤ 1 + Real.log B := by
  have hlog := Real.log_nonneg (show 1 ≤ B by linarith)
  linarith

/-- Safe natural-number rounding for arguments at least one. -/
theorem cw_ceil_le_twice {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  linarith

theorem cw_R_bounds (d ν : ℕ) (B : ℝ) (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    (ν : ℝ) * (1 + Real.log B) ≤ ((cwParameters d ν B).R : ℝ) ∧
      ((cwParameters d ν B).R : ℝ) ≤ 2 * (ν : ℝ) * (1 + Real.log B) := by
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hx := one_le_mul_of_one_le_of_one_le hνr (cw_weight_one_le hB)
  constructor
  · exact Nat.le_ceil _
  · simpa only [cwParameters, mul_assoc] using cw_ceil_le_twice hx

theorem cw_S_bounds (d ν : ℕ) (B : ℝ) (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    (ν : ℝ) ^ 2 * (1 + Real.log B) ≤ ((cwParameters d ν B).S : ℝ) ∧
      ((cwParameters d ν B).S : ℝ) ≤ 2 * (ν : ℝ) ^ 2 * (1 + Real.log B) := by
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hx := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hνr)
    (cw_weight_one_le hB)
  constructor
  · exact Nat.le_ceil _
  · simpa only [cwParameters, mul_assoc] using cw_ceil_le_twice hx

/-- The two rounded quantities are comparable without division. -/
theorem cw_rounding_ratios (d ν : ℕ) (B : ℝ) (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    ν * (cwParameters d ν B).R ≤ 2 * (cwParameters d ν B).S ∧
      (cwParameters d ν B).S ≤ 2 * ν * (cwParameters d ν B).R := by
  obtain ⟨hRl, hRu⟩ := cw_R_bounds d ν B hν hB
  obtain ⟨hSl, hSu⟩ := cw_S_bounds d ν B hν hB
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hmulR := mul_le_mul_of_nonneg_left hRu hν0
  have hmulRl := mul_le_mul_of_nonneg_left hRl
    (show (0 : ℝ) ≤ 2 * ν by nlinarith)
  constructor
  · have h : (ν : ℝ) * ((cwParameters d ν B).R : ℝ) ≤
        2 * ((cwParameters d ν B).S : ℝ) := by nlinarith
    exact_mod_cast h
  · have h : ((cwParameters d ν B).S : ℝ) ≤
        2 * (ν : ℝ) * ((cwParameters d ν B).R : ℝ) := by nlinarith
    exact_mod_cast h

/-- Subtracting one also covers the boundary case where T is a power of two. -/
theorem cw_dyadic_window (ν : ℕ) (hν : 2 ≤ ν) :
    2 ^ Nat.log 2 (ν ^ 6 - 1) < ν ^ 6 ∧
      ν ^ 6 ≤ 2 * 2 ^ Nat.log 2 (ν ^ 6 - 1) := by
  have hT : 1 < ν ^ 6 := Nat.one_lt_pow (by decide) (by omega)
  have hpred : ν ^ 6 - 1 ≠ 0 := by omega
  have hu := Nat.pow_log_le_self 2 hpred
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ν ^ 6 - 1)
  rw [pow_succ (2 : ℕ) (Nat.log 2 (ν ^ 6 - 1))] at hl
  constructor <;> omega

/-- The fixed threshold gives a generous natural-number reserve. -/
theorem cw_last_power_large (d ν : ℕ) (hν : 384 * d + 4 ≤ ν) :
    96 * d * ν ^ 4 < 2 ^ Nat.log 2 (ν ^ 6 - 1) := by
  have hν1 : 1 ≤ ν := by omega
  have hν2 : 2 ≤ ν := by omega
  have hν0 : 0 < ν := by omega
  have hνself : ν ≤ ν ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left ν hν1
  have hνsq : 192 * d < ν ^ 2 := by omega
  have hgap : 2 * (96 * d * ν ^ 4) < ν ^ 6 := by
    calc
      2 * (96 * d * ν ^ 4) = ν ^ 4 * (192 * d) := by ring
      _ < ν ^ 4 * ν ^ 2 := mul_lt_mul_of_pos_left hνsq (pow_pos hν0 _)
      _ = ν ^ 6 := by ring
  have hwindow := (cw_dyadic_window ν hν2).2
  omega

/-- The sixfold dimension reserve for the later Siegel step. -/
theorem cw_dimension_margin (d ν : ℕ) (B : ℝ) (hν : 1 ≤ ν) (hB : 2 ≤ B) :
    6 * d * (cwParameters d ν B).T ^ 2 * (cwParameters d ν B).S ≤
      (cwParameters d ν B).R * (cwParameters d ν B).M *
        ((cwParameters d ν B).L + 1) ^ 2 := by
  have hratio := (cw_rounding_ratios d ν B hν hB).2
  change 6 * d * (ν ^ 6) ^ 2 * (cwParameters d ν B).S ≤
    (cwParameters d ν B).R * (12 * d * ν ^ 5) * (ν ^ 4 + 1) ^ 2
  have hsquare : (ν ^ 4) ^ 2 ≤ (ν ^ 4 + 1) ^ 2 := by
    simpa only [pow_two] using
      Nat.mul_le_mul (Nat.le_succ (ν ^ 4)) (Nat.le_succ (ν ^ 4))
  calc
    _ ≤ 6 * d * (ν ^ 6) ^ 2 * (2 * ν * (cwParameters d ν B).R) :=
      Nat.mul_le_mul_left _ hratio
    _ = (cwParameters d ν B).R * (12 * d * ν ^ 5) * (ν ^ 4) ^ 2 := by ring
    _ ≤ (cwParameters d ν B).R * (12 * d * ν ^ 5) * (ν ^ 4 + 1) ^ 2 :=
      Nat.mul_le_mul_left _ hsquare

/-- All finite concluding conditions for every B≥2. -/
theorem cw_parameter_facts (d ν : ℕ) (B : ℝ) (hd : 1 ≤ d)
    (hν : 384 * d + 4 ≤ ν) (hB : 2 ≤ B) :
    CWParameterFacts (cwParameters d ν B) := by
  let P := cwParameters d ν B
  have hν1 : 1 ≤ ν := by omega
  have hν2 : 2 ≤ ν := by omega
  have hν0 : 0 < ν := by omega
  have hd0 : 0 < d := by omega
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν0
  have hW : (0 : ℝ) < 1 + Real.log B :=
    zero_lt_one.trans_le (cw_weight_one_le hB)
  have hR : 0 < P.R := Nat.ceil_pos.mpr (mul_pos hνr hW)
  have hS : 0 < P.S := Nat.ceil_pos.mpr (mul_pos (pow_pos hνr _) hW)
  have hM : 0 < P.M :=
    Nat.mul_pos (Nat.mul_pos (by decide) hd0) (pow_pos hν0 _)
  have hT : 0 < P.T := pow_pos hν0 _
  have hwindow := cw_dyadic_window ν hν2
  have hlarge := cw_last_power_large d ν hν
  have hsupport : P.L < 2 ^ P.last := by
    have hcoeff : 1 ≤ 96 * d := by omega
    have hsmall : ν ^ 4 ≤ 96 * d * ν ^ 4 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (ν ^ 4) hcoeff
    exact hsmall.trans_lt hlarge
  have hratio : ν * P.R ≤ 2 * P.S := (cw_rounding_ratios d ν B hν1 hB).1
  have hdegree : P.R * P.M ≤ 24 * d * ν ^ 4 * P.S := by
    change P.R * (12 * d * ν ^ 5) ≤ _
    calc
      _ = (12 * d * ν ^ 4) * (ν * P.R) := by ring
      _ ≤ (12 * d * ν ^ 4) * (2 * P.S) := Nat.mul_le_mul_left _ hratio
      _ = 24 * d * ν ^ 4 * P.S := by ring
  have hfour : 4 * (P.R * P.M) < 2 ^ P.last * P.S := by
    calc
      _ ≤ 4 * (24 * d * ν ^ 4 * P.S) := Nat.mul_le_mul_left 4 hdegree
      _ = (96 * d * ν ^ 4) * P.S := by ring
      _ < 2 ^ P.last * P.S := mul_lt_mul_of_pos_right hlarge hS
  have hdegreepos : 0 < P.R * P.M := Nat.mul_pos hR hM
  have hroots : P.R * P.M < (2 ^ P.last * P.S) / 2 := by omega
  exact ⟨hR, hM, hS, hT, hwindow.1, hsupport, hroots⟩

/-- The choice is completely independent of the later height B. -/
theorem cw_parameter_arithmetic : cwParameterArithmetic := by
  intro d hd g hg N hN
  let ν : ℕ := N + 384 * d + ⌈1000 * g⌉₊ + 4
  have hNν : N ≤ ν := by dsimp [ν]; omega
  have hνlarge : 384 * d + 4 ≤ ν := by dsimp [ν]; omega
  have hνpos : (0 : ℝ) < ν := by
    have hνnat : 0 < ν := by omega
    exact_mod_cast hνnat
  have hceil : 1000 * g ≤ (⌈1000 * g⌉₊ : ℝ) := Nat.le_ceil _
  have hceilν : ⌈1000 * g⌉₊ < ν := by dsimp [ν]; omega
  have hgν : 1000 * g < (ν : ℝ) :=
    hceil.trans_lt (by exact_mod_cast hceilν)
  refine ⟨ν, hNν, ?_⟩
  intro B hB
  refine ⟨cw_parameter_facts d ν B hd hνlarge hB, ?_⟩
  have hscale : 0 < cwScale ν 7 B :=
    mul_pos (pow_pos hνpos _) (zero_lt_one.trans_le (cw_weight_one_le hB))
  have hstep : cwScale ν 8 B = (ν : ℝ) * cwScale ν 7 B := by
    unfold cwScale
    ring
  have hmul := mul_lt_mul_of_pos_right hgν hscale
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000), hstep]
  nlinarith

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_weight_one_le
#print axioms LambertDigits.Transcendence.LinearForms.cw_ceil_le_twice
#print axioms LambertDigits.Transcendence.LinearForms.cw_R_bounds
#print axioms LambertDigits.Transcendence.LinearForms.cw_S_bounds
#print axioms LambertDigits.Transcendence.LinearForms.cw_rounding_ratios
#print axioms LambertDigits.Transcendence.LinearForms.cw_dyadic_window
#print axioms LambertDigits.Transcendence.LinearForms.cw_last_power_large
#print axioms LambertDigits.Transcendence.LinearForms.cw_dimension_margin
#print axioms LambertDigits.Transcendence.LinearForms.cw_parameter_facts
#print axioms LambertDigits.Transcendence.LinearForms.cw_parameter_arithmetic
