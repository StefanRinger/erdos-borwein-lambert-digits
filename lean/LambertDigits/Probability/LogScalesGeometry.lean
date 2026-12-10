import LambertDigits.Probability.LogScalesDiagonal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Pure geometry of the logarithmic shells from Lemma.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset Set
namespace LambertDigits.Probability

/-- Logarithmic shell times with fixed ratio 3/2. -/
def logShellTime (j : ℕ) : ℝ := (3 / 2 : ℝ) ^ j

def logShellBoundary (j : ℕ) : ℝ := Real.exp (logShellTime j)

def logShell (j : ℕ) : Set ℝ := Ioc (logShellBoundary j) (logShellBoundary (j + 1))

def logShellWidth (j : ℕ) : ℝ := logShellTime (j + 1) - logShellTime j

@[simp] theorem log_shell_time_zero : logShellTime 0 = 1 := by simp [logShellTime]

@[simp] theorem log_shell_boundary_zero : logShellBoundary 0 = Real.exp 1 := by simp [logShellBoundary]

theorem log_shell_time_pos (j : ℕ) : 0 < logShellTime j := by unfold logShellTime; positivity

theorem log_shell_time_succ (j : ℕ) :
    logShellTime (j + 1) = (3 / 2 : ℝ) * logShellTime j := by
  simp only [logShellTime, pow_succ, mul_comm]

theorem log_shell_time_strict_mono : StrictMono logShellTime :=
  pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3 / 2)

theorem log_shell_time_tendsto : Tendsto logShellTime atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)

theorem log_shell_boundary_pos (j : ℕ) : 0 < logShellBoundary j := Real.exp_pos _

theorem log_shell_boundary_strict_mono : StrictMono logShellBoundary :=
  Real.exp_strictMono.comp log_shell_time_strict_mono

theorem log_shell_boundary_tendsto : Tendsto logShellBoundary atTop atTop :=
  Real.tendsto_exp_atTop.comp log_shell_time_tendsto

@[simp] theorem log_shell_boundary_log (j : ℕ) : Real.log (logShellBoundary j) = logShellTime j :=
  Real.log_exp _

theorem log_shell_width_eq (j : ℕ) : logShellWidth j = logShellTime j / 2 := by
  rw [logShellWidth, log_shell_time_succ]
  ring

theorem log_shell_width_pos (j : ℕ) : 0 < logShellWidth j := by
  rw [log_shell_width_eq]
  exact div_pos (log_shell_time_pos j) (by norm_num)

/-- The complete logarithmic shell widths telescope exactly. -/
theorem log_shell_widths_sum (n : ℕ) :
    (∑ j ∈ range n, logShellWidth j) = logShellTime n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, logShellWidth]
    ring

/-- Every scale above the first boundary has a unique half-open index. -/
theorem log_shell_index {X : ℝ} (hX : logShellBoundary 0 ≤ X) :
    ∃ j : ℕ, logShellBoundary j ≤ X ∧ X < logShellBoundary (j + 1) := by
  have hex : ∃ n : ℕ, X < logShellBoundary n :=
    (log_shell_boundary_tendsto.eventually (eventually_gt_atTop X)).exists
  let n := Nat.find hex
  have hn : X < logShellBoundary n := Nat.find_spec hex
  have hn0 : 0 < n := by
    by_contra h
    have he : n = 0 := Nat.eq_zero_of_not_pos h
    rw [he] at hn
    linarith
  refine ⟨n - 1, ?_, ?_⟩
  · apply le_of_not_gt
    exact Nat.find_min hex (Nat.sub_lt hn0 (by norm_num : 0 < (1 : ℕ)))
  · simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0.ne')] using hn

theorem log_shell_index_unique {X : ℝ} {i j : ℕ}
    (hi : logShellBoundary i ≤ X ∧ X < logShellBoundary (i + 1))
    (hj : logShellBoundary j ≤ X ∧ X < logShellBoundary (j + 1)) : i = j := by
  apply le_antisymm
  · by_contra h
    have hji : j + 1 ≤ i := by omega
    have hb := log_shell_boundary_strict_mono.monotone hji
    linarith [hi.1, hj.2]
  · by_contra h
    have hij : i + 1 ≤ j := by omega
    have hb := log_shell_boundary_strict_mono.monotone hij
    linarith [hj.1, hi.2]

/-- Crucial for an arbitrary final partial interval: the next shell
boundary in logarithmic coordinates is at most 3/2 times logX. -/
theorem log_shell_next_time_le {X : ℝ} {j : ℕ} (hX : logShellBoundary j ≤ X) :
    logShellTime (j + 1) ≤ (3 / 2 : ℝ) * Real.log X := by
  have hlog := Real.log_le_log (log_shell_boundary_pos j) hX
  rw [log_shell_boundary_log] at hlog
  rw [log_shell_time_succ]
  exact mul_le_mul_of_nonneg_left hlog (by norm_num)

/-- The half-open geometric shells are pairwise disjoint. -/
theorem log_shell_disjoint {i j : ℕ} (hij : i ≠ j) : Disjoint (logShell i) (logShell j) := by
  apply Set.disjoint_left.mpr
  intro X hXi hXj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := log_shell_boundary_strict_mono.monotone (Nat.succ_le_of_lt hlt)
    exact (not_lt_of_ge (hXi.2.trans h)) hXj.1
  · have h := log_shell_boundary_strict_mono.monotone (Nat.succ_le_of_lt hgt)
    exact (not_lt_of_ge (hXj.2.trans h)) hXi.1

/-- An exact finite decomposition without overlap at the boundaries. -/
theorem log_shell_union_range (n : ℕ) :
    (⋃ j ∈ range n, logShell j) = Ioc (logShellBoundary 0) (logShellBoundary n) := by
  apply Set.Subset.antisymm
  · intro X hX
    obtain ⟨j, hj, hXj⟩ := Set.mem_iUnion₂.mp hX
    have h0 := log_shell_boundary_strict_mono.monotone (Nat.zero_le j)
    have hn := log_shell_boundary_strict_mono.monotone (Nat.succ_le_of_lt (mem_range.mp hj))
    exact ⟨h0.trans_lt hXj.1, hXj.2.trans hn⟩
  · exact Ioc_subset_biUnion_Ioc n logShellBoundary

theorem log_shell_union_iio (n : ℕ) :
    (⋃ j < n, logShell j) = Ioc (logShellBoundary 0) (logShellBoundary n) := by
  simpa only [Finset.mem_range] using log_shell_union_range n

/-- All shells together contain exactly the scales above the first boundary. -/
theorem log_shell_union : (⋃ j, logShell j) = Ioi (logShellBoundary 0) := by
  ext X
  constructor
  · intro hX
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hX
    exact (log_shell_boundary_strict_mono.monotone (Nat.zero_le j)).trans_lt hj.1
  · intro hX
    have hex : ∃ n : ℕ, X ≤ logShellBoundary n :=
      (log_shell_boundary_tendsto.eventually (eventually_ge_atTop X)).exists
    obtain ⟨n, hn⟩ := hex
    have hu : X ∈ ⋃ j ∈ range n, logShell j := by
      rw [log_shell_union_range]
      exact ⟨hX, hn⟩
    obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hu
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- The paper scale whose exponent window is exactly the j-th shell. -/
def logShellTestX (j : ℕ) : ℝ := Real.exp ((5 / 3 : ℝ) * logShellTime j)

theorem log_shell_test_x_pos (j : ℕ) : 0 < logShellTestX j := Real.exp_pos _

@[simp] theorem log_shell_test_x_log (j : ℕ) :
    Real.log (logShellTestX j) = (5 / 3 : ℝ) * logShellTime j := Real.log_exp _

theorem log_shell_test_x_tendsto : Tendsto logShellTestX atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 3) log_shell_time_tendsto)

theorem log_shell_test_x_lower_boundary (j : ℕ) :
    (logShellTestX j) ^ (3 / 5 : ℝ) = logShellBoundary j := by
  rw [logShellTestX, ← Real.exp_mul, logShellBoundary]
  congr 1
  ring

theorem log_shell_test_x_upper_boundary (j : ℕ) :
    (logShellTestX j) ^ (9 / 10 : ℝ) = logShellBoundary (j + 1) := by
  rw [logShellTestX, ← Real.exp_mul, logShellBoundary, log_shell_time_succ]
  congr 1
  ring

theorem log_shell_test_window (j : ℕ) :
    Ioc ((logShellTestX j) ^ (3 / 5 : ℝ)) ((logShellTestX j) ^ (9 / 10 : ℝ)) =
      logShell j := by
  rw [log_shell_test_x_lower_boundary, log_shell_test_x_upper_boundary]
  rfl

/-- Conversion from the paper normalization logX to the actual shell width. -/
theorem log_shell_test_x_log_div_width (j : ℕ) :
    Real.log (logShellTestX j) / logShellWidth j = (10 / 3 : ℝ) := by
  rw [log_shell_test_x_log, log_shell_width_eq]
  have ht : logShellTime j ≠ 0 := (log_shell_time_pos j).ne'
  field_simp
  ring

#print axioms log_shell_test_x_lower_boundary
#print axioms log_shell_test_x_upper_boundary
#print axioms log_shell_index
#print axioms log_shell_next_time_le
#print axioms log_shell_union_range
end LambertDigits.Probability
