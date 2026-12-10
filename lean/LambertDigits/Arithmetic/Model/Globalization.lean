import LambertDigits.Arithmetic.Model.Assumptions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # From every dyadic scale to a lower natural density

This file formalizes the first elementary implication in the proof of
`thm:omega-unconditional` (Theorem 4.1).  The number of dyadic steps is
chosen first; the output scale is then taken above an explicit threshold.
No arithmetic input and no existence of a natural density are used.
-/

open Finset

namespace LambertDigits.Arithmetic.Model

/-- Exact partition of the prefix at `2Y` into the prefix at `Y` and `(Y,2Y]`.
The two natural floors include all rounding effects. -/
theorem prefixCount_add_dyadicCount (p : ℕ → Prop) (Y : ℝ) (hY : 0 ≤ Y) :
    prefixCount p Y + dyadicCount p Y = prefixCount p (2 * Y) := by
  classical
  have hfloor : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
  let s := (Icc 1 ⌊2 * Y⌋₊).filter p
  have hlo : s.filter (fun m => m ≤ ⌊Y⌋₊) = (Icc 1 ⌊Y⌋₊).filter p := by
    ext m
    simp only [s, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, hp⟩, h2⟩
      exact ⟨⟨h1, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨⟨h1, h2.trans hfloor⟩, hp⟩, h2⟩
  have hhi : s.filter (fun m => ¬m ≤ ⌊Y⌋₊) =
      (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter p := by
    ext m
    simp only [s, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, hlo⟩
      exact ⟨⟨lt_of_not_ge hlo, h2⟩, hp⟩
    · rintro ⟨⟨hlo, h2⟩, hp⟩
      exact ⟨⟨⟨by omega, h2⟩, hp⟩, not_le_of_gt hlo⟩
  have hc := card_filter_add_card_filter_not (s := s) (fun m => m ≤ ⌊Y⌋₊)
  rw [hlo, hhi] at hc
  exact hc

/-- A fixed finite number of dyadic intervals gives this exact lower bound.
This is the finite calculation before either limit in Theorem.
-/
theorem dyadic_increment_iterate (A : ℝ → ℝ) (a Y₀ : ℝ)
    (hA : ∀ x, 0 ≤ A x)
    (hstep : ∀ Y, Y₀ ≤ Y → a * Y ≤ A (2 * Y) - A Y) :
    ∀ k : ℕ, ∀ Y : ℝ, Y₀ ≤ Y → 0 ≤ Y →
      a * ((2 : ℝ) ^ k - 1) * Y ≤ A ((2 : ℝ) ^ k * Y) := by
  intro k
  induction k with
  | zero =>
      intro Y _ _
      simpa using hA Y
  | succ k ih =>
      intro Y hY₀ hY
      have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hlarge : Y₀ ≤ (2 : ℝ) ^ k * Y := by
        apply hY₀.trans
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hY
      have hs := hstep ((2 : ℝ) ^ k * Y) hlarge
      have hi := ih Y hY₀ hY
      rw [pow_succ]
      have heq : (2 : ℝ) ^ k * 2 * Y = 2 * ((2 : ℝ) ^ k * Y) := by ring
      rw [heq]
      nlinarith

/-- Abstract dyadic-to-global implication, with real scales and explicit
threshold quantifiers.  The proof follows the fixed-`k` argument in the paper. -/
theorem global_lower_of_dyadic_increment (A : ℝ → ℝ) (d : ℝ)
    (hA : ∀ x, 0 ≤ A x)
    (hlocal : ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧
      ∀ Y : ℝ, Y₀ ≤ Y → (d - ε) * Y ≤ A (2 * Y) - A Y) :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → (d - ε) * x ≤ A x := by
  intro ε hε
  obtain ⟨Y₀, hY₀, hstep⟩ := hlocal (ε / 2) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * d / ε)
  have hkpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hpone : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hpbound : 2 * d < ε * (2 : ℝ) ^ k := by
    have hdiv : 2 * d / ε < (2 : ℝ) ^ k := hk.trans_le hkpow
    have hh := (div_lt_iff₀ hε).mp hdiv
    nlinarith
  refine ⟨Y₀ * (2 : ℝ) ^ k, ?_, ?_⟩
  · have hh := mul_le_mul hY₀ hpone (by norm_num : (0 : ℝ) ≤ 1)
        (by linarith : 0 ≤ Y₀)
    simpa using hh
  · intro x hx
    have hxy : Y₀ ≤ x / (2 : ℝ) ^ k := (le_div_iff₀ hp).mpr hx
    have hy : 0 ≤ x / (2 : ℝ) ^ k := by linarith
    have hit := dyadic_increment_iterate A (d - ε / 2) Y₀ hA hstep k
      (x / (2 : ℝ) ^ k) hxy hy
    have hxid : (2 : ℝ) ^ k * (x / (2 : ℝ) ^ k) = x := by
      field_simp
    rw [hxid] at hit
    have hcoeff : (d - ε) * (2 : ℝ) ^ k ≤
        (d - ε / 2) * ((2 : ℝ) ^ k - 1) := by nlinarith
    calc
      (d - ε) * x = ((d - ε) * (2 : ℝ) ^ k) * (x / (2 : ℝ) ^ k) := by
        rw [mul_assoc, hxid]
      _ ≤ ((d - ε / 2) * ((2 : ℝ) ^ k - 1)) * (x / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hcoeff hy
      _ ≤ A x := hit

/-- Theorem implies Theorem, with no extra assumption.
-/
theorem empty_global_of_empty_dyadic (h : emptyDyadic) : emptyGlobal := by
  apply global_lower_of_dyadic_increment (fun x => (V x : ℝ)) (Real.exp (-1))
      (fun x => Nat.cast_nonneg (V x))
  intro ε hε
  obtain ⟨Y₀, hY₀, hlocal⟩ := h ε hε
  refine ⟨Y₀, hY₀, ?_⟩
  intro Y hY
  have hYpos : 0 ≤ Y := by linarith
  have hc : (V Y : ℝ) + (Vdyadic Y : ℝ) = (V (2 * Y) : ℝ) := by
    exact_mod_cast prefixCount_add_dyadicCount (fun m => Hplus m = 0) Y hYpos
  have hv := hlocal Y hY
  linarith

#print axioms LambertDigits.Arithmetic.Model.empty_global_of_empty_dyadic

end LambertDigits.Arithmetic.Model
