import LambertDigits.Applications.Classical.Definitions
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic

/-! # The minimal window parameters from Section

`Y` is real, as in the paper. `sliceExtraLength` is the positive difference
`I - i₀`, so the definition of `sliceWindowLength` enforces precisely
`I > i₀`. The slice sum contains all positive divisors, in particular 1.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

/-- The least positive index with `B^i > 2qηY`. -/
def sliceFirstIndex (B q : ℕ) (eta Y : ℝ) : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ 2 * (q : ℝ) * eta * Y < (B : ℝ) ^ i}

/-- The least positive extra length with `B^j ≥ 48q(9η+1)Y`. -/
def sliceExtraLength (B q : ℕ) (eta Y : ℝ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ 48 * (q : ℝ) * (9 * eta + 1) * Y ≤ (B : ℝ) ^ j}

/-- The actual window endpoint `I(Y)` from Lemma.
-/
def sliceWindowLength (B q : ℕ) (eta Y : ℝ) : ℕ :=
  sliceFirstIndex B q eta Y + sliceExtraLength B q eta Y

/-- `Δ_p(m)` with the exact valuation `v` held fixed. -/
def sliceSum (c : ℕ → ℤ) (p v m : ℕ) : ℤ :=
  ∑ a ∈ m.divisors.filter (fun a => a.factorization p = v), c a

private theorem exists_positive_pow_gt {B : ℕ} (hB : 2 ≤ B) (C : ℝ) :
    ∃ i : ℕ, 1 ≤ i ∧ C < (B : ℝ) ^ i := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (max C 1) hb
  refine ⟨i, ?_, (le_max_left C 1).trans_lt hi⟩
  by_contra h
  have hi0 : i = 0 := by omega
  rw [hi0, pow_zero] at hi
  exact (not_lt_of_ge (le_max_right C 1)) hi

/-- Existence of the first minimal parameter and satisfaction of its threshold. -/
theorem sliceFirstIndex_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ) (eta Y : ℝ) :
    1 ≤ sliceFirstIndex B q eta Y ∧
      2 * (q : ℝ) * eta * Y < (B : ℝ) ^ sliceFirstIndex B q eta Y :=
  Nat.sInf_mem (exists_positive_pow_gt hB _)

/-- Existence of the minimal extra length and satisfaction of its threshold. -/
theorem sliceExtraLength_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ) (eta Y : ℝ) :
    1 ≤ sliceExtraLength B q eta Y ∧
      48 * (q : ℝ) * (9 * eta + 1) * Y ≤
        (B : ℝ) ^ sliceExtraLength B q eta Y := by
  have hs : {j : ℕ | 1 ≤ j ∧
      48 * (q : ℝ) * (9 * eta + 1) * Y ≤ (B : ℝ) ^ j}.Nonempty := by
    obtain ⟨i, hi, hp⟩ := exists_positive_pow_gt hB (48 * (q : ℝ) * (9 * eta + 1) * Y)
    exact ⟨i, hi, hp.le⟩
  exact Nat.sInf_mem hs

/-- Every earlier positive index misses the first strict threshold. -/
theorem sliceFirstIndex_min {B q i : ℕ} {eta Y : ℝ}
    (hi : 1 ≤ i) (hilt : i < sliceFirstIndex B q eta Y) :
    (B : ℝ) ^ i ≤ 2 * (q : ℝ) * eta * Y := by
  apply le_of_not_gt
  intro hp
  exact Nat.notMem_of_lt_sInf hilt ⟨hi, hp⟩

/-- Every earlier positive index misses the second weak threshold. -/
theorem sliceExtraLength_min {B q j : ℕ} {eta Y : ℝ}
    (hj : 1 ≤ j) (hjlt : j < sliceExtraLength B q eta Y) :
    (B : ℝ) ^ j < 48 * (q : ℝ) * (9 * eta + 1) * Y := by
  apply lt_of_not_ge
  intro hp
  exact Nat.notMem_of_lt_sInf hjlt ⟨hj, hp⟩

/-- The window endpoint exceeds the distinguished index and satisfies
the literal second threshold from the paper. -/
theorem sliceWindowLength_spec {B : ℕ} (hB : 2 ≤ B) (q : ℕ) (eta Y : ℝ) :
    sliceFirstIndex B q eta Y < sliceWindowLength B q eta Y ∧
      48 * (q : ℝ) * (9 * eta + 1) * Y ≤
        (B : ℝ) ^ (sliceWindowLength B q eta Y - sliceFirstIndex B q eta Y) := by
  obtain ⟨hi, hp⟩ := sliceExtraLength_spec hB q eta Y
  constructor
  · simp only [sliceWindowLength]
    omega
  · simpa only [sliceWindowLength, Nat.add_sub_cancel_left] using hp

private theorem index_le_log_bound {B n : ℕ} (hB : 2 ≤ B)
    {C Y : ℝ} (hC : 0 ≤ C) (hY : 1 ≤ Y) (hn : 1 ≤ n)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < n → (B : ℝ) ^ j ≤ C * Y) :
    (n : ℝ) ≤ Real.logb B Y + Real.logb B (C + 1) + 1 := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hb0 : (0 : ℝ) < B := lt_trans zero_lt_one hb
  have hy0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hc0 : 0 < C + 1 := by linarith
  have hlog : 0 ≤ Real.logb B Y := Real.logb_nonneg hb hY
  have hlogc : 0 ≤ Real.logb B (C + 1) := Real.logb_nonneg hb (by linarith)
  by_cases hn1 : n = 1
  · subst n
    norm_num only [Nat.cast_one]
    linarith
  · have hpred : 1 ≤ n - 1 := by omega
    have hpow : (B : ℝ) ^ (n - 1) ≤ (C + 1) * Y := by
      calc
        _ ≤ C * Y := hmin (n - 1) hpred (by omega)
        _ ≤ (C + 1) * Y := by nlinarith
    have hlogpow := Real.logb_le_logb_of_le hb (pow_pos hb0 (n - 1)) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one,
      Real.logb_mul hc0.ne' hy0.ne'] at hlogpow
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast] at hlogpow
    linarith

/-- An explicit additive constant in `I(Y) ≤ 2 log_B Y + O(1)`. -/
def sliceWindowConstant (B q : ℕ) (eta : ℝ) : ℝ :=
  Real.logb B (2 * (q : ℝ) * eta + 1) +
    Real.logb B (48 * (q : ℝ) * (9 * eta + 1) + 1) + 2

/-- The upper logarithmic window bound already holds for every `Y ≥ 1`. -/
theorem sliceWindowLength_le_log {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {eta Y : ℝ} (heta : 0 ≤ eta) (hY : 1 ≤ Y) :
    (sliceWindowLength B q eta Y : ℝ) ≤
      2 * Real.logb B Y + sliceWindowConstant B q eta := by
  have hfirst := index_le_log_bound hB
    (show 0 ≤ 2 * (q : ℝ) * eta by positivity) hY
    (sliceFirstIndex_spec hB q eta Y).1
    (fun j hj hjlt => sliceFirstIndex_min hj hjlt)
  have hextra := index_le_log_bound hB
    (show 0 ≤ 48 * (q : ℝ) * (9 * eta + 1) by positivity) hY
    (sliceExtraLength_spec hB q eta Y).1
    (fun j hj hjlt => (sliceExtraLength_min hj hjlt).le)
  simp only [sliceWindowLength, Nat.cast_add, sliceWindowConstant]
  linarith

/-- The concrete constant 65 in Corollary follows from the
logarithmic window bound; the threshold may depend on `B,q,η`.
-/
theorem sliceWindowLength_eventually_le_65_log {B : ℕ} (hB : 2 ≤ B)
    (q : ℕ) {eta : ℝ} (heta : 0 ≤ eta) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      32 * (sliceWindowLength B q eta Y : ℝ) ≤ 65 * Real.logb B Y := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hevent : ∀ᶠ Y : ℝ in atTop,
      32 * sliceWindowConstant B q eta ≤ Real.logb B Y :=
    (Real.tendsto_logb_atTop hb).eventually
      (eventually_ge_atTop (32 * sliceWindowConstant B q eta))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hevent
  refine ⟨max Y₀ 1, le_max_right _ _, ?_⟩
  intro Y hY
  have hY1 : 1 ≤ Y := (le_max_right Y₀ 1).trans hY
  have hl := hY₀ Y ((le_max_left Y₀ 1).trans hY)
  have hw := sliceWindowLength_le_log hB q heta hY1
  linarith

end LambertDigits.Thin
