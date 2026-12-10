import LambertDigits.Probability.Foundations
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Discrete diagonal selection for Lemma

For each fixed test index, a validity threshold is chosen once.
The slow index is the largest test permitted up to j whose threshold
has already been passed. Neither an uncountable test family nor a
selection depending on later random values is used.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset
namespace LambertDigits.Probability

/-- A threshold chosen once for each fixed discrete test. -/
def logScalesThreshold (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) (R : ℕ) : ℕ :=
  Classical.choose (eventually_atTop.mp (hP R))

theorem log_scales_threshold_spec (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) (R j : ℕ)
    (hj : logScalesThreshold P hP R ≤ j) : P R j :=
  Classical.choose_spec (eventually_atTop.mp (hP R)) j hj

/-- The largest test permitted up to j whose validity threshold has already been reached. -/
def logScalesIndex (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) (j : ℕ) : ℕ :=
  Nat.findGreatest (fun R => logScalesThreshold P hP R ≤ j) j

theorem log_scales_index_le (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) (j : ℕ) : logScalesIndex P hP j ≤ j :=
  Nat.findGreatest_le j

/-- The concrete selection can even be monotone. -/
theorem log_scales_index_mono (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) : Monotone (logScalesIndex P hP) := by
  intro i j hij
  exact Nat.findGreatest_mono (fun _ h => h.trans hij) hij

/-- Every fixed test index is eventually reached by the selection. -/
theorem log_scales_index_tendsto (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) : Tendsto (logScalesIndex P hP) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  apply eventually_atTop.mpr
  refine ⟨max R (logScalesThreshold P hP R), ?_⟩
  intro j hj
  exact Nat.le_findGreatest ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)

/-- After the zeroth threshold, the selected valid set is nonempty. -/
theorem log_scales_index_eventually (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) :
    ∀ᶠ j in atTop, P (logScalesIndex P hP j) j := by
  apply eventually_atTop.mpr
  refine ⟨logScalesThreshold P hP 0, ?_⟩
  intro j hj
  apply log_scales_threshold_spec P hP
  exact Nat.findGreatest_spec (P := fun R => logScalesThreshold P hP R ≤ j)
    (Nat.zero_le j) hj

/-- An abstract discrete diagonal component for the countable family fixed earlier. -/
theorem log_scales_diagonal (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ j, r j ≤ j) ∧
      ∀ᶠ j in atTop, P (r j) j :=
  ⟨logScalesIndex P hP, log_scales_index_tendsto P hP,
    log_scales_index_le P hP, log_scales_index_eventually P hP⟩

/-- A strengthened form with monotone selection, if the shell construction needs it. -/
theorem log_scales_diagonal_monotone (P : ℕ → ℕ → Prop)
    (hP : ∀ R, ∀ᶠ j in atTop, P R j) :
    ∃ r : ℕ → ℕ, Monotone r ∧ Tendsto r atTop atTop ∧ (∀ j, r j ≤ j) ∧
      ∀ᶠ j in atTop, P (r j) j :=
  ⟨logScalesIndex P hP, log_scales_index_mono P hP, log_scales_index_tendsto P hP,
    log_scales_index_le P hP, log_scales_index_eventually P hP⟩

/-- At fixed R, finitely many convergent errors can simultaneously be
placed below the fixed positive threshold 1/(R+1)². -/
theorem log_scales_sum_eventually (a : ℕ → ℕ → ℝ)
    (ha : ∀ R, Tendsto (a R) atTop (𝓝 0)) (R : ℕ) :
    ∀ᶠ j in atTop, (∑ i ∈ range (R + 1), a i j) ≤ 1 / (((R + 1 : ℕ) : ℝ) ^ 2) := by
  have hs : Tendsto (fun j => ∑ i ∈ range (R + 1), a i j) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (range (R + 1)) (fun i _ => ha i)
  have heps : (0 : ℝ) < 1 / (((R + 1 : ℕ) : ℝ) ^ 2) := by positivity
  exact (hs.eventually (eventually_lt_nhds heps)).mono (fun _ h => h.le)

/-- A directly usable prefix-sum formulation for tests 0…r(j).
Nonnegativity is not yet needed for this discrete selection step. -/
theorem log_scales_sum_diagonal (a : ℕ → ℕ → ℝ)
    (ha : ∀ R, Tendsto (a R) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ j, r j ≤ j) ∧
      ∀ᶠ j in atTop, (∑ i ∈ range (r j + 1), a i j) ≤
        1 / (((r j + 1 : ℕ) : ℝ) ^ 2) := by
  exact log_scales_diagonal
    (fun R j => (∑ i ∈ range (R + 1), a i j) ≤ 1 / (((R + 1 : ℕ) : ℝ) ^ 2))
    (log_scales_sum_eventually a ha)

#print axioms log_scales_diagonal
#print axioms log_scales_sum_diagonal
end LambertDigits.Probability
