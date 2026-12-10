import LambertDigits.Probability.VoidPath
import LambertDigits.Probability.Entropy

/-! # Costs and freezing events of the void path

Pathwise parts of Proposition. Costs are zero on inactive steps
by case distinction, in particular at a certain rate `p = 1`.
No entropy budget under a new law is used.
-/
noncomputable section
open scoped BigOperators
open Finset Real
namespace LambertDigits.Probability

/-- Predictable costs; the inactive branch contains no logarithm. -/
def voidZeta (B : ℝ) (p hit : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if voidActive B (p n) (voidPath B p hit n) then -log (1 - p n) else 0

/-- Zero is absorbing, even if freezing occurs later. -/
theorem void_density_zero_succ (B : ℝ) (p hit : ℕ → ℝ) {n : ℕ}
    (hz : (voidPath B p hit n).density = 0) :
    (voidPath B p hit (n + 1)).density = 0 := by
  classical
  by_cases ha : voidActive B (p n) (voidPath B p hit n)
  · simp [void_path_succ, voidStep, ha, hz]
  · simp [void_path_succ, voidStep, ha, hz]

/-- A path killed by an active hit cannot revive. -/
theorem void_density_zero_remains (B : ℝ) (p hit : ℕ → ℝ) {n k : ℕ}
    (hnk : n ≤ k) (hz : (voidPath B p hit n).density = 0) :
    (voidPath B p hit k).density = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hz
  | succ k hk ih => exact void_density_zero_succ B p hit ih

/-- Positive terminal density forces positive density at every earlier time. -/
theorem void_density_pos_before (B : ℝ) (p hit : ℕ → ℝ)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) {n k : ℕ} (hnk : n ≤ k)
    (hk : 0 < (voidPath B p hit k).density) :
    0 < (voidPath B p hit n).density := by
  have hn := void_density_nonneg B p hit hh n
  by_contra h
  have hz : (voidPath B p hit n).density = 0 := le_antisymm (le_of_not_gt h) hn
  have hzk := void_density_zero_remains B p hit hnk hz
  linarith

/-- No hit can occur on a surviving active step. -/
theorem void_active_hit_zero (B : ℝ) (p hit : ℕ → ℝ)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) {n : ℕ}
    (ha : voidActive B (p n) (voidPath B p hit n))
    (hn : 0 < (voidPath B p hit (n + 1)).density) : hit n = 0 := by
  classical
  rcases hh n with h0 | h1
  · exact h0
  · have hz : (voidPath B p hit (n + 1)).density = 0 := by
      simp [void_path_succ, voidStep, ha, h1]
    linarith

/-- The logarithm of positive terminal density as the sum of predictable costs. -/
theorem void_log_density (B : ℝ) (p hit : ℕ → ℝ)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) (k : ℕ)
    (hk : 0 < (voidPath B p hit k).density) :
    log (voidPath B p hit k).density = ∑ n ∈ range k, voidZeta B p hit n := by
  classical
  induction k with
  | zero => simp [voidPath]
  | succ k ih =>
    have hprev := void_density_pos_before B p hit hh (Nat.le_succ k) hk
    have hi := ih hprev
    rw [sum_range_succ]
    by_cases ha : voidActive B (p k) (voidPath B p hit k)
    · have hhit := void_active_hit_zero B p hit hh ha hk
      simp only [void_path_succ, voidStep, ha, if_true, hhit, sub_zero, mul_one,
        voidZeta]
      rw [log_div hprev.ne' (void_active_denominator ha).ne', hi]
      simp only [voidZeta]
      ring
    · simpa [void_path_succ, voidStep, ha, voidZeta] using hi

/-- All active costs are nonnegative. -/
theorem void_zeta_nonneg (B : ℝ) (p hit : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (n : ℕ) : 0 ≤ voidZeta B p hit n := by
  classical
  by_cases ha : voidActive B (p n) (voidPath B p hit n)
  · simp only [voidZeta, ha, if_true]
    apply neg_nonneg.2
    exact log_nonpos (void_active_denominator ha).le (by have h := hp n; linarith)
  · simp [voidZeta, ha]

/-- Certain hits are frozen before the quotient and cost exactly zero. -/
theorem void_zeta_rate_one (B : ℝ) (p hit : ℕ → ℝ) {n : ℕ}
    (hp : p n = 1) : voidZeta B p hit n = 0 := by
  classical
  have ha : ¬ voidActive B (p n) (voidPath B p hit n) := by
    intro h
    have hh := h.2.2
    rw [hp] at hh
    norm_num at hh
  simp [voidZeta, ha]

/-- On positive density, the terminal logarithm is nonnegative. -/
theorem void_log_density_nonneg (B : ℝ) (p hit : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hh : ∀ n, hit n = 0 ∨ hit n = 1) (k : ℕ)
    (hk : 0 < (voidPath B p hit k).density) :
    0 ≤ log (voidPath B p hit k).density := by
  rw [void_log_density B p hit hh k hk]
  exact sum_nonneg (fun n _ => void_zeta_nonneg B p hit hp n)

/-- Positive terminal density is at least one. -/
theorem void_density_ge_one (B : ℝ) (p hit : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hh : ∀ n, hit n = 0 ∨ hit n = 1) (k : ℕ)
    (hk : 0 < (voidPath B p hit k).density) :
    1 ≤ (voidPath B p hit k).density := by
  have hlog := void_log_density_nonneg B p hit hp hh k hk
  have h := exp_le_exp.mpr hlog
  simpa only [exp_zero, exp_log hk] using h

/-- Once the density threshold is reached, the density value remains unchanged. -/
theorem void_threshold_stable (B : ℝ) (p hit : ℕ → ℝ) {n k : ℕ}
    (hnk : n ≤ k) (hn : B ≤ (voidPath B p hit n).density) :
    (voidPath B p hit k).density = (voidPath B p hit n).density := by
  classical
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hBk : B ≤ (voidPath B p hit k).density := by rw [ih]; exact hn
    have ha : ¬ voidActive B (p k) (voidPath B p hit k) :=
      fun h => not_lt_of_ge hBk h.2.1
    simpa [void_path_succ, voidStep, ha] using ih

/-- A threshold event pays at least `log B` in terminal costs. -/
theorem void_threshold_log (B : ℝ) (p hit : ℕ → ℝ) (hB : 0 < B)
    {n k : ℕ} (hnk : n ≤ k) (hn : B ≤ (voidPath B p hit n).density) :
    log B ≤ log (voidPath B p hit k).density := by
  rw [void_threshold_stable B p hit hnk hn]
  exact log_le_log hB hn

/-- Without either freezing cause, all steps before k are active. -/
theorem void_active_without_freeze (B : ℝ) (p hit : ℕ → ℝ) (k : ℕ)
    (hL : ∀ n, n < k → (voidPath B p hit n).density < B)
    (hp : ∀ n, n < k → p n ≤ 1 / 2) :
    ∀ n, n < k → voidActive B (p n) (voidPath B p hit n) := by
  classical
  have hf : ∀ n, n ≤ k → (voidPath B p hit n).frozen = false := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hnk
      have hlt : n < k := Nat.lt_of_succ_le hnk
      have ha : voidActive B (p n) (voidPath B p hit n) :=
        ⟨ih hlt.le, hL n hlt, hp n hlt⟩
      simp [void_path_succ, voidStep, ha]
  exact fun n hn => ⟨hf n hn.le, hL n hn, hp n hn⟩

/-- On positive terminal density, a nonempty field can arise only through
a density threshold or a rate above 1/2. Both freezing mechanisms remain visible. -/
theorem void_nonempty_implies_freeze (B : ℝ) (p hit : ℕ → ℝ)
    (hh : ∀ n, hit n = 0 ∨ hit n = 1) (k : ℕ)
    (hk : 0 < (voidPath B p hit k).density)
    (hHit : 0 < ∑ n ∈ range k, hit n) :
    (∃ n, n ≤ k ∧ B ≤ (voidPath B p hit n).density) ∨
      (∃ n, n < k ∧ 1 / 2 < p n) := by
  classical
  by_cases hL : ∃ n, n ≤ k ∧ B ≤ (voidPath B p hit n).density
  · exact Or.inl hL
  right
  by_contra hp
  have hL' : ∀ n, n < k → (voidPath B p hit n).density < B := by
    intro n hn
    exact lt_of_not_ge (fun h => hL ⟨n, hn.le, h⟩)
  have hp' : ∀ n, n < k → p n ≤ 1 / 2 := by
    intro n hn
    exact le_of_not_gt (fun h => hp ⟨n, hn, h⟩)
  have ha := void_active_without_freeze B p hit k hL' hp'
  have hzero : ∑ n ∈ range k, hit n = 0 := by
    apply sum_eq_zero
    intro n hn
    have hlt := mem_range.1 hn
    exact void_active_hit_zero B p hit hh (ha n hlt)
      (void_density_pos_before B p hit hh (Nat.succ_le_of_lt hlt) hk)
  linarith

/-- Pointwise KL cost control, including every frozen step. -/
theorem void_weighted_cost_le (B : ℝ) (p hit : ℕ → ℝ)
    (hB : 1 ≤ B) (hp : ∀ n, 0 ≤ p n) (hh : ∀ n, hit n = 0 ∨ hit n = 1)
    (n : ℕ) :
    (voidPath B p hit n).density * voidZeta B p hit n ≤
      (voidPath B p hit n).density * p n + 4 * B * (p n) ^ 2 := by
  classical
  have hL := void_density_nonneg B p hit hh n
  have hcap := void_density_le B p hit hB hh n
  by_cases ha : voidActive B (p n) (voidPath B p hit n)
  · simp only [voidZeta, ha, if_true]
    have hcost := mul_le_mul_of_nonneg_left (neg_log_one_sub_le (hp n) ha.2.2) hL
    have hsquare := mul_le_mul_of_nonneg_right hcap (sq_nonneg (p n))
    nlinarith
  · simp only [voidZeta, ha, if_false, mul_zero]
    have hfirst := mul_nonneg hL (hp n)
    have hsecond : 0 ≤ 4 * B * (p n) ^ 2 := by positivity
    linarith

end LambertDigits.Probability
