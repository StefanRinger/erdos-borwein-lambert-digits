import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic reconstruction on an arbitrary good-scale filter

Local increments must converge on the same filter after every fixed
dyadic shrinking. The filter need not be invariant under those shrinkings.
The global linear majorant controls the remaining source or height prefix.
-/

open Filter
open scoped Topology

namespace LambertDigits.Pairs.Logarithmic

/-- The fraction of the prefix remaining after `J` dyadic blocks. -/
noncomputable def dyadicRemainderFactor (J : ℕ) : ℝ := (1 / 2) ^ J

theorem dyadic_remainder_factor_pos (J : ℕ) : 0 < dyadicRemainderFactor J := by
  unfold dyadicRemainderFactor
  positivity

theorem dyadic_remainder_factor_eq (J : ℕ) :
    dyadicRemainderFactor J = 1 / (2 : ℝ) ^ J := by
  simp only [dyadicRemainderFactor, div_pow, one_pow]

theorem dyadic_remainder_factor_succ (J : ℕ) :
    dyadicRemainderFactor (J + 1) = dyadicRemainderFactor J / 2 := by
  simp only [dyadicRemainderFactor, pow_succ]
  ring

theorem dyadic_remainder_factor_double (J : ℕ) (x : ℝ) :
    2 * (dyadicRemainderFactor (J + 1) * x) = dyadicRemainderFactor J * x := by
  rw [dyadic_remainder_factor_succ]
  ring

/-- Finite telescoping reconstruction. Every fixed block index is checked
on the original filter, without composing that filter with a shrinking map. -/
theorem dyadic_reconstruction_finite (F : ℝ → ℝ) {l : Filter ℝ} {a : ℝ}
    (hinc : ∀ j : ℕ,
      Tendsto (fun x : ℝ =>
        (F (2 * (dyadicRemainderFactor (j + 1) * x)) -
          F (dyadicRemainderFactor (j + 1) * x)) /
            (dyadicRemainderFactor (j + 1) * x)) l (𝓝 a)) (J : ℕ) :
    Tendsto (fun x : ℝ => (F x - F (dyadicRemainderFactor J * x)) / x)
      l (𝓝 (a * (1 - dyadicRemainderFactor J))) := by
  induction J with
  | zero =>
    simpa only [dyadicRemainderFactor, pow_zero, one_mul, sub_self, zero_div,
      mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0))
  | succ J ih =>
    have hh := ih.add ((hinc J).const_mul (dyadicRemainderFactor (J + 1)))
    have hvalue : a * (1 - dyadicRemainderFactor J) +
        dyadicRemainderFactor (J + 1) * a =
          a * (1 - dyadicRemainderFactor (J + 1)) := by
      simp only [dyadic_remainder_factor_succ]
      ring
    rw [hvalue] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro x
    dsimp
    rw [dyadic_remainder_factor_double]
    by_cases hx : x = 0
    · subst x
      simp
    · have hrest : dyadicRemainderFactor (J + 1) ≠ 0 :=
        ne_of_gt (dyadic_remainder_factor_pos (J + 1))
      field_simp [hx, hrest]
      <;> ring

/-- The internal power form of the two-sided reconstruction theorem.

The prefix remainder is at most `C*2^(-J)`; after subtracting the target,
its absolute value is at most `(C+|a|)*2^(-J)`. Thus no assumption `0≤a`
is needed. The linear majorant holds at all sufficiently large scales. -/
theorem dyadic_reconstruction_powers (F : ℝ → ℝ)
    {l : Filter ℝ} {C a : ℝ} (hl : l ≤ atTop) (_hC : 0 ≤ C)
    (hbound : ∀ᶠ x : ℝ in atTop, 0 ≤ F x ∧ F x ≤ C * x)
    (hinc : ∀ j : ℕ,
      Tendsto (fun x : ℝ =>
        (F (2 * (dyadicRemainderFactor (j + 1) * x)) -
          F (dyadicRemainderFactor (j + 1) * x)) /
            (dyadicRemainderFactor (j + 1) * x)) l (𝓝 a)) :
    Tendsto (fun x : ℝ => F x / x) l (𝓝 a) := by
  have hpow : Tendsto (fun J : ℕ => (C + |a|) * dyadicRemainderFactor J)
      atTop (𝓝 0) := by
    simpa only [dyadicRemainderFactor, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C + |a|)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (C + |a|) * dyadicRemainderFactor J < ε / 2 :=
    ((tendsto_order.mp hpow).2 (ε / 2) (by positivity)).exists
  have hsmall := (Metric.tendsto_nhds.mp
    (dyadic_reconstruction_finite F hinc J)) (ε / 2) (by positivity)
  have hscale : Tendsto (fun x : ℝ => dyadicRemainderFactor J * x) l atTop :=
    (tendsto_id.const_mul_atTop (dyadic_remainder_factor_pos J)).mono_left hl
  filter_upwards [hsmall, (eventually_gt_atTop (0 : ℝ)).filter_mono hl,
    hscale.eventually hbound] with x hx hx0 hFx
  have hsmall' :
      |(F x - F (dyadicRemainderFactor J * x)) / x -
        a * (1 - dyadicRemainderFactor J)| < ε / 2 := by
    simpa only [Real.dist_eq] using hx
  have hratio0 : 0 ≤ F (dyadicRemainderFactor J * x) / x :=
    div_nonneg hFx.1 hx0.le
  have hratio : F (dyadicRemainderFactor J * x) / x ≤
      C * dyadicRemainderFactor J := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [hFx.2]
  have htail : |F (dyadicRemainderFactor J * x) / x -
      a * dyadicRemainderFactor J| ≤ (C + |a|) * dyadicRemainderFactor J := by
    calc
      |F (dyadicRemainderFactor J * x) / x - a * dyadicRemainderFactor J| =
          |F (dyadicRemainderFactor J * x) / x + -(a * dyadicRemainderFactor J)| := by
        rw [sub_eq_add_neg]
      _ ≤ |F (dyadicRemainderFactor J * x) / x| +
          |-(a * dyadicRemainderFactor J)| := abs_add_le _ _
      _ = F (dyadicRemainderFactor J * x) / x + |a| * dyadicRemainderFactor J := by
        rw [abs_of_nonneg hratio0, abs_neg, abs_mul,
          abs_of_nonneg (dyadic_remainder_factor_pos J).le]
      _ ≤ C * dyadicRemainderFactor J + |a| * dyadicRemainderFactor J :=
        add_le_add_left hratio _
      _ = (C + |a|) * dyadicRemainderFactor J := by ring
  rw [Real.dist_eq]
  calc
    |F x / x - a| =
        |((F x - F (dyadicRemainderFactor J * x)) / x -
            a * (1 - dyadicRemainderFactor J)) +
          (F (dyadicRemainderFactor J * x) / x - a * dyadicRemainderFactor J)| := by
      congr 1
      ring
    _ ≤ |(F x - F (dyadicRemainderFactor J * x)) / x -
          a * (1 - dyadicRemainderFactor J)| +
        |F (dyadicRemainderFactor J * x) / x - a * dyadicRemainderFactor J| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsmall' (htail.trans_lt hJ)
    _ = ε := by ring

/-- Two-sided reconstruction with exactly the factors `1/2^(j+1)`,
as in the common scale selection. The statement also holds for a
good-scale filter not closed under dilations. -/
theorem dyadic_reconstruction (F : ℝ → ℝ)
    {l : Filter ℝ} {C a : ℝ} (hl : l ≤ atTop) (hC : 0 ≤ C)
    (hbound : ∀ᶠ x : ℝ in atTop, 0 ≤ F x ∧ F x ≤ C * x)
    (hinc : ∀ j : ℕ,
      Tendsto (fun x : ℝ =>
        (F (2 * ((1 / (2 : ℝ) ^ (j + 1)) * x)) -
          F ((1 / (2 : ℝ) ^ (j + 1)) * x)) /
            ((1 / (2 : ℝ) ^ (j + 1)) * x)) l (𝓝 a)) :
    Tendsto (fun x : ℝ => F x / x) l (𝓝 a) := by
  apply dyadic_reconstruction_powers F hl hC hbound
  intro j
  simpa only [dyadic_remainder_factor_eq] using hinc j

#print axioms dyadic_remainder_factor_double
#print axioms dyadic_reconstruction_finite
#print axioms dyadic_reconstruction_powers
#print axioms dyadic_reconstruction

end LambertDigits.Pairs.Logarithmic
