import LambertDigits.Digits.Laws.Arithmetic
import LambertDigits.Digits.Foundation.BinaryObstruction.Series
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.BigOperators.Field

/-!
# All sources of a height and the exact rearrangement of the series

The column mass is a sum over all sources. The finite bound
`n ≤ 2*h(n)` serves only to represent the fiber finitely;
no source is selected or discarded.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Laws

noncomputable section

def columnMass (h u : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ n ∈ Icc 1 (2 * a), if h n = a then u n else 0

theorem columnMass_real (h u : ℕ → ℕ) (a : ℕ) :
    (columnMass h u a : ℝ) =
      ∑ n ∈ Icc 1 (2 * a), if h n = a then (u n : ℝ) else 0 := by
  simp [columnMass]

@[simp] theorem columnMass_zero (h u : ℕ → ℕ) : columnMass h u 0 = 0 := by
  simp [columnMass]

theorem columnMass_padded (h u : ℕ → ℕ)
    (hh : ∀ n, n ≤ 2 * h n) {a M : ℕ} (ha : a ≤ M) :
    columnMass h u a =
      ∑ n ∈ Icc 1 (2 * M), if h n = a then u n else 0 := by
  unfold columnMass
  apply sum_subset
  · intro n hn
    have hnn := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hnn.1, hnn.2.trans (Nat.mul_le_mul_left 2 ha)⟩
  · intro n hn hnsmall
    by_cases hna : h n = a
    · have hnn : n ≤ 2 * a := hna ▸ hh n
      exact False.elim (hnsmall (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, hnn⟩))
    · simp [hna]

/-- Summing a height prefix counts each source at most once. -/
theorem sum_columnMass_le (h u : ℕ → ℕ) (hh : ∀ n, n ≤ 2 * h n) (M : ℕ) :
    (∑ a ∈ Icc 1 M, columnMass h u a) ≤ ∑ n ∈ Icc 1 (2 * M), u n := by
  classical
  calc
    _ = ∑ a ∈ Icc 1 M, ∑ n ∈ Icc 1 (2 * M), if h n = a then u n else 0 := by
      apply sum_congr rfl
      intro a ha
      exact columnMass_padded h u hh (mem_Icc.mp ha).2
    _ = ∑ n ∈ Icc 1 (2 * M), ∑ a ∈ Icc 1 M, if h n = a then u n else 0 :=
      sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      by_cases hhM : h n ∈ Icc 1 M
      · rw [sum_eq_single (h n)]
        · simp
        · intro a ha hne
          simp [Ne.symm hne]
        · exact fun hnot => False.elim (hnot hhM)
      · have hz : (∑ a ∈ Icc 1 M, if h n = a then u n else 0) = 0 := by
          apply sum_eq_zero
          intro a ha
          have hne : h n ≠ a := fun he => hhM (he ▸ ha)
          simp [hne]
        rw [hz]
        exact Nat.zero_le _

/-- Source first moment `C` gives height-prefix first moment `2*C`. -/
theorem columnMass_prefix_le (h u : ℕ → ℕ) (hh : ∀ n, n ≤ 2 * h n)
    {C : ℝ} (hu : ∀ N : ℕ, (∑ n ∈ Icc 1 N, (u n : ℝ)) ≤ C * N) (M : ℕ) :
    (∑ a ∈ Icc 1 M, (columnMass h u a : ℝ)) ≤ (2 * C) * M := by
  have hnat := sum_columnMass_le h u hh M
  have hcast : (∑ a ∈ Icc 1 M, (columnMass h u a : ℝ)) ≤
      ∑ n ∈ Icc 1 (2 * M), (u n : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ _ := hcast
    _ ≤ C * ((2 * M : ℕ) : ℝ) := hu _
    _ = _ := by push_cast; ring

theorem source_bound_hMinus (n : ℕ) : n ≤ 2 * hMinus n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact source_le_two_hMinus hn

theorem source_bound_hTau (n : ℕ) : n ≤ 2 * hTau n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact source_le_two_hTau hn

def unitMark (n : ℕ) : ℕ := if n = 0 then 0 else 1

theorem unitMark_prefix_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, (unitMark n : ℝ)) ≤ (1 : ℝ) * N := by
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      simp [unitMark, hn0]
    _ = _ := by simp

/-- Every fiber sum in the absolutely convergent series is finite and exact. -/
theorem tsum_fiber_eq_columnMass (h u : ℕ → ℕ)
    (hh : ∀ n, n ≤ 2 * h n) (hu0 : u 0 = 0) (a : ℕ) :
    (∑' n : h ⁻¹' {a}, (u n.val : ℝ) / (2 : ℝ) ^ h n.val) =
      (columnMass h u a : ℝ) / (2 : ℝ) ^ a := by
  classical
  rw [_root_.tsum_subtype (h ⁻¹' {a}) (fun n : ℕ => (u n : ℝ) / (2 : ℝ) ^ h n)]
  have hfin :
      (∑' n : ℕ, (h ⁻¹' {a}).indicator
        (fun n => (u n : ℝ) / (2 : ℝ) ^ h n) n) =
      ∑ n ∈ Icc 1 (2 * a), (h ⁻¹' {a}).indicator
        (fun n => (u n : ℝ) / (2 : ℝ) ^ h n) n := by
    apply tsum_eq_sum
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, hu0, Set.indicator]
    · by_cases hna : h n = a
      · exact False.elim (hn (mem_Icc.mpr ⟨by omega, hna ▸ hh n⟩))
      · simp [Set.indicator, hna]
  rw [hfin, columnMass_real, sum_div]
  apply sum_congr rfl
  intro n hn
  by_cases hna : h n = a
  · simp [Set.indicator, hna]
  · simp [Set.indicator, hna]

theorem hasSum_columnMass (h u : ℕ → ℕ)
    (hh : ∀ n, n ≤ 2 * h n) (hu0 : u 0 = 0)
    (hs : Summable (fun n : ℕ => (u n : ℝ) / (2 : ℝ) ^ h n)) :
    HasSum (fun a : ℕ => (columnMass h u a : ℝ) / (2 : ℝ) ^ a)
      (∑' n : ℕ, (u n : ℝ) / (2 : ℝ) ^ h n) := by
  have hf := hs.hasSum.tsum_fiberwise h
  simpa only [tsum_fiber_eq_columnMass h u hh hu0] using hf

/-- The requested unmarked number starts at n=1; the zero term is explicitly zero. -/
def qTwo : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (2 : ℝ) ^ omega n / (2 : ℝ) ^ n

theorem summable_qTwo_terms :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
      (2 : ℝ) ^ omega n / (2 : ℝ) ^ n) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) := by
    simpa only [div_eq_mul_inv, one_mul, inv_pow] using
      (hasSum_coe_mul_geometric_of_norm_lt_one
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
  apply Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) _ hs
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn]
    exact div_le_div_of_nonneg_right (by exact_mod_cast two_pow_omega_le hn) (by positivity)

theorem qTwo_eq_height_series :
    qTwo = ∑' n : ℕ, (unitMark n : ℝ) / (2 : ℝ) ^ hMinus n := by
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, unitMark]
  · simp only [hn, if_false, unitMark, Nat.cast_one]
    exact omega_term_eq_height hn

theorem erdosBorwein_eq_height_series :
    LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2 =
      ∑' n : ℕ, (markU n : ℝ) / (2 : ℝ) ^ hTau n := by
  rw [← LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue_eq_erdosBorwein (by decide : 2 ≤ 2)]
  unfold LambertDigits.Digits.Foundation.BinaryObstruction.coeffValue
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, markU, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  · exact tau_term_eq_mark_height hn

theorem summable_unit_height :
    Summable (fun n : ℕ => (unitMark n : ℝ) / (2 : ℝ) ^ hMinus n) := by
  apply summable_qTwo_terms.congr
  intro n
  by_cases hn : n = 0
  · simp [hn, unitMark]
  · simp only [hn, if_false, unitMark, Nat.cast_one]
    exact omega_term_eq_height hn

theorem summable_mark_height :
    Summable (fun n : ℕ => (markU n : ℝ) / (2 : ℝ) ^ hTau n) := by
  apply (LambertDigits.Digits.Foundation.BinaryObstruction.summable_coeffTerms (by decide : 2 ≤ 2)).congr
  intro n
  by_cases hn : n = 0
  · simp [hn, markU, LambertDigits.Digits.Foundation.BinaryObstruction.tau]
  · exact tau_term_eq_mark_height hn

end
end LambertDigits.Digits.Laws
