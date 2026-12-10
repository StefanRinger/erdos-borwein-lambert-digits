import LambertDigits.Pairs.EqualValues.LargeDistances
import LambertDigits.Arithmetic.Model.Mertens

/-!
# Mertens and the uniform bound for large gaps

The constants and threshold are shared by both signs.
The statements hold for every real x above the threshold and every
natural-number gap; no set of scales is selected.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

private theorem moment_envelope_of_mertens {x B : ℝ}
    (hx : 0 ≤ x)
    (hM : LambertDigits.Arithmetic.Model.primeReciprocal x ≤ Real.log (Real.log x) + B + 1)
    (k : ℕ) :
    (⌊x⌋₊ : ℝ) * Real.exp (((3 : ℝ) / 2 - 1) *
        ∑ p ∈ (⌊x⌋₊).primesLE, (p : ℝ)⁻¹ + LambertDigits.Arithmetic.Model.momentError ((3 : ℝ) / 2)) /
          ((3 : ℝ) / 2) ^ k ≤
      Real.exp ((B + 1) / 2 + LambertDigits.Arithmetic.Model.momentError ((3 : ℝ) / 2)) * x *
        Real.exp (Real.log (Real.log x) / 2) / ((3 : ℝ) / 2) ^ k := by
  have hprime : (∑ p ∈ (⌊x⌋₊).primesLE, (p : ℝ)⁻¹) ≤
      Real.log (Real.log x) + B + 1 := hM
  have hexp : Real.exp (((3 : ℝ) / 2 - 1) *
        ∑ p ∈ (⌊x⌋₊).primesLE, (p : ℝ)⁻¹ + LambertDigits.Arithmetic.Model.momentError ((3 : ℝ) / 2)) ≤
      Real.exp (Real.log (Real.log x) / 2 +
        ((B + 1) / 2 + LambertDigits.Arithmetic.Model.momentError ((3 : ℝ) / 2))) := by
    apply Real.exp_le_exp.mpr
    linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ x * Real.exp (Real.log (Real.log x) / 2 +
        ((B + 1) / 2 + LambertDigits.Arithmetic.Model.momentError ((3 : ℝ) / 2))) :=
      mul_le_mul (Nat.floor_le hx) hexp (Real.exp_pos _).le hx
    _ = _ := by rw [Real.exp_add]; ring

/-- The explicit exponential moment decay holds jointly for plus and minus. -/
theorem exists_gap_moment_envelopes :
    ∃ M : ℝ, 0 < M ∧ ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ k : ℕ,
        (gapPlus x k : ℝ) ≤ M * x * Real.exp (Real.log (Real.log x) / 2) /
          ((3 : ℝ) / 2) ^ k ∧
        (gapMinus x k : ℝ) ≤ M * x * Real.exp (Real.log (Real.log x) / 2) /
          ((3 : ℝ) / 2) ^ k := by
  obtain ⟨B, hB⟩ := LambertDigits.Arithmetic.Model.mertens_threshold
  obtain ⟨X, hX, hbound⟩ := hB 1 (by norm_num)
  refine ⟨Real.exp ((B + 1) / 2 + LambertDigits.Arithmetic.Model.momentError ((3 : ℝ) / 2)),
    Real.exp_pos _, X, hX, ?_⟩
  intro x hx k
  have hx0 : 0 ≤ x := le_trans (by linarith) hx
  have hprime : LambertDigits.Arithmetic.Model.primeReciprocal x ≤ Real.log (Real.log x) + B + 1 := by
    have hh := (abs_le.mp (hbound x hx)).2
    linarith
  have he := moment_envelope_of_mertens hx0 hprime k
  constructor
  · exact (gapPlus_moment_bound x k (by norm_num) (by norm_num)).trans he
  · exact (gapMinus_moment_bound x k (by norm_num) (by norm_num)).trans he

/-- The numerical choice 100 is well above the minimum required size. -/
theorem exp_moment_tail {lam : ℝ} (hlam : 0 ≤ lam) {k : ℕ}
    (hk : 100 * lam < (k : ℝ)) :
    Real.exp (lam / 2) / ((3 : ℝ) / 2) ^ k ≤ Real.exp (-3 * lam) := by
  have hz : (0 : ℝ) < 3 / 2 := by norm_num
  have hlog : (1 : ℝ) / 4 ≤ Real.log ((3 : ℝ) / 2) := by
    have hh := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num at hh
    linarith
  have hprod : (k : ℝ) / 4 ≤ (k : ℝ) * Real.log ((3 : ℝ) / 2) := by
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
    nlinarith
  have hpow : Real.exp ((k : ℝ) * Real.log ((3 : ℝ) / 2)) = ((3 : ℝ) / 2) ^ k := by
    rw [← Real.log_pow]
    exact Real.exp_log (pow_pos hz k)
  calc
    _ = Real.exp (lam / 2 - (k : ℝ) * Real.log ((3 : ℝ) / 2)) := by
      rw [Real.exp_sub, hpow]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem exp_neg_three_log_log {x : ℝ} (hx : 1 < x) :
    Real.exp (-3 * Real.log (Real.log x)) = 1 / (Real.log x) ^ 3 := by
  have hp : 0 < (Real.log x) ^ 3 := pow_pos (Real.log_pos hx) 3
  have hh : Real.exp (3 * Real.log (Real.log x)) = (Real.log x) ^ 3 := by
    calc
      Real.exp (3 * Real.log (Real.log x)) =
          Real.exp (Real.log ((Real.log x) ^ 3)) := by rw [Real.log_pow]; norm_num
      _ = _ := Real.exp_log hp
  rw [show -3 * Real.log (Real.log x) = -(3 * Real.log (Real.log x)) by ring,
    Real.exp_neg, hh, one_div]

/-- Section, with no open mathematical input: both gap fibers
have a uniform O(x/(log x)^3) bound for k>100 log log x.
-/
theorem large_distances :
    ∃ M : ℝ, 0 < M ∧ ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x → 0 ≤ Real.log (Real.log x) → ∀ k : ℕ,
        100 * Real.log (Real.log x) < (k : ℝ) →
        (gapPlus x k : ℝ) ≤ M * x / (Real.log x) ^ 3 ∧
        (gapMinus x k : ℝ) ≤ M * x / (Real.log x) ^ 3 := by
  obtain ⟨M, hM, X, hX, hbounds⟩ := exists_gap_moment_envelopes
  refine ⟨M, hM, X, hX, ?_⟩
  intro x hx hlam k hk
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith) hx
  have hx0 : 0 ≤ x := le_of_lt (lt_trans zero_lt_one hx1)
  have htail := mul_le_mul_of_nonneg_left (exp_moment_tail hlam hk) (mul_nonneg hM.le hx0)
  rw [exp_neg_three_log_log hx1] at htail
  have he : M * x * Real.exp (Real.log (Real.log x) / 2) / ((3 : ℝ) / 2) ^ k ≤
      M * x / (Real.log x) ^ 3 := by
    calc
      M * x * Real.exp (Real.log (Real.log x) / 2) / ((3 : ℝ) / 2) ^ k =
          M * x * (Real.exp (Real.log (Real.log x) / 2) / ((3 : ℝ) / 2) ^ k) := by ring
      _ ≤ M * x * (1 / (Real.log x) ^ 3) := htail
      _ = _ := by ring
  exact ⟨(hbounds x hx k).1.trans he, (hbounds x hx k).2.trans he⟩

#check @LambertDigits.Pairs.EqualValues.large_distances
#print axioms large_distances

end LambertDigits.Pairs.EqualValues
