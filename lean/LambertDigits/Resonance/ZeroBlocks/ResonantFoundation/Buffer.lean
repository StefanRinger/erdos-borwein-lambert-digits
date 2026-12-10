import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact exponent buffers and the improved small-tail majorant

All inequalities are written with natural-number additions, so no truncated
subtraction can obscure the forbidden interval. The small-tail majorant has
constant one: the extra factor `c` in the supplied proof is unnecessary.
-/

namespace LambertDigits.Digits.Foundation.Resonant

def trueHit (J E r K F width h : ℕ) : Prop :=
  E + r * K + r * F + 1 ≤ J ∧ J ≤ E + r * K + r * F + width + h

def bufferedHit (J E r K width h Δ : ℕ) : Prop :=
  E + r * K + 1 ≤ J ∧ J ≤ E + r * K + width + h + r * Δ

theorem bufferedHit_of_trueHit {J E r K F width h Δ : ℕ}
    (hhit : trueHit J E r K F width h) (hF : F ≤ Δ) :
    bufferedHit J E r K width h Δ := by
  have hmul := Nat.mul_le_mul_left r hF
  unfold trueHit at hhit
  unfold bufferedHit
  omega

theorem buffer_implication {J E r K F width h Δ d D : ℕ}
    (hhit : trueHit J E r K F width h)
    (hnot : ¬(bufferedHit J E r K width h Δ ∧ d ≤ D)) :
    Δ < F ∨ D < d := by
  by_cases hF : F ≤ Δ
  · have hb := bufferedHit_of_trueHit hhit hF
    right
    exact Nat.lt_of_not_ge (fun hd => hnot ⟨hb, hd⟩)
  · left
    omega

theorem no_hit_dichotomy {J e width h : ℕ}
    (hnot : ¬(e + 1 ≤ J ∧ J ≤ e + width + h)) :
    J ≤ e ∨ e + width + h < J := by omega

theorem integral_term_of_exponent_le (c u e J : ℕ) (hJ : J ≤ e) :
    c ^ J ∣ u * c ^ e :=
  dvd_trans (pow_dvd_pow c hJ) (dvd_mul_left _ _)

theorem small_term_of_exponent_gap {c u : ℝ} {e J width h : ℕ}
    (hc : 1 < c) (hu : u ≤ c ^ h) (hgap : e + width + h < J) :
    u * c ^ e / c ^ J < 1 / c ^ width := by
  have hc0 : 0 < c := by linarith
  apply (div_lt_div_iff₀ (pow_pos hc0 J) (pow_pos hc0 width)).mpr
  rw [one_mul]
  calc
    (u * c ^ e) * c ^ width ≤ (c ^ h * c ^ e) * c ^ width :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu (pow_nonneg hc0.le e)) (pow_nonneg hc0.le width)
    _ = c ^ (e + width + h) := by simp only [pow_add]; ring
    _ < c ^ J := pow_lt_pow_right₀ hc hgap

theorem small_tail_exponent_budget {J E r K F width h Δ : ℕ}
    (hsmall : E + r * K + r * F + width + h < J) (hF : F ≤ Δ) :
    width + h + (E + r * K + r * F) +
      (J - (E + r * K + h + width + r * Δ)) ≤ J := by
  have hmul := Nat.mul_le_mul_left r hF
  omega

/-- The sharp pointwise small-tail bound. There is no extra multiplicative `c`. -/
theorem small_tail_majorant {c u : ℝ} {J E r K F width h Δ : ℕ}
    (hc : 1 ≤ c) (hu : u ≤ c ^ h)
    (hsmall : E + r * K + r * F + width + h < J) (hF : F ≤ Δ) :
    c ^ width * (u * c ^ (E + r * K + r * F) / c ^ J) ≤
      1 / c ^ (J - (E + r * K + h + width + r * Δ)) := by
  have hc0 : 0 < c := by linarith
  let e := E + r * K + r * F
  let s := J - (E + r * K + h + width + r * Δ)
  change c ^ width * (u * c ^ e / c ^ J) ≤ 1 / c ^ s
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hc0 J) (pow_pos hc0 s)).mpr
  rw [one_mul]
  calc
    (c ^ width * (u * c ^ e)) * c ^ s ≤
        (c ^ width * (c ^ h * c ^ e)) * c ^ s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu (pow_nonneg hc0.le e))
          (pow_nonneg hc0.le width)) (pow_nonneg hc0.le s)
    _ = c ^ (width + h + e + s) := by simp only [pow_add]; ring
    _ ≤ c ^ J := pow_le_pow_right₀ hc (small_tail_exponent_budget hsmall hF)

end LambertDigits.Digits.Foundation.Resonant
