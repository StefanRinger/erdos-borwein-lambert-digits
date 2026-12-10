import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ShiftedFubini
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AWindowSums
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ASmallSums

/-! # Actual one-point reversal for the exceptional branches of Theorem

The bad condition is intrinsic to the integer m=n+j.  The column geometry
is used before the arithmetic exceptional-set bound.  In particular the
small bad branch is bounded by its weighted sum, not by a union of shifts.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem trueHit_grid_card_le (J : Finset ℕ) (t E r K F width h : ℕ)
    (ht : 0 < t) :
    ((J.filter (fun j => trueHit (t * j) E r K F width h)).card : ℝ) ≤
      ((width + h : ℕ) : ℝ) / t + 1 := by
  have heq : J.filter (fun j => trueHit (t * j) E r K F width h) =
      J.filter (fun j => E + r * K + r * F < t * j ∧
        t * j ≤ (E + r * K + r * F) + (width + h)) := by
    apply filter_congr
    intro j hj
    unfold trueHit
    omega
  rw [heq]
  exact lattice_window_card_le J t (E + r * K + r * F) (width + h) ht

theorem trueHit_bad_count_le {N : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (t r width : ℕ) (ht : 0 < t) (E K F h : ℕ → ℕ) (Bad : ℕ → Prop) :
    (((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J,
      Bad (n + j) ∧ trueHit (t * j) (E (n + j)) r (K (n + j))
        (F (n + j)) width (h (n + j)))).card : ℝ) ≤
      ∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (((width + h m : ℕ) : ℝ) / t + 1) := by
  have hrev := shifted_union_count_le_columns J hJ
    (fun m j => Bad m ∧ trueHit (t * j) (E m) r (K m) (F m) width (h m))
  apply hrev.trans
  rw [sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases hb : Bad m
  · simpa [hb] using trueHit_grid_card_le J t (E m) r (K m) (F m) width (h m) ht
  · simp [hb]

theorem bufferedHit_bad_count_le {N : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (t r width Δ : ℕ) (ht : 0 < t) (E K h : ℕ → ℕ) (Bad : ℕ → Prop) :
    (((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J,
      Bad (n + j) ∧ bufferedHit (t * j) (E (n + j)) r (K (n + j))
        width (h (n + j)) Δ)).card : ℝ) ≤
      ∑ m ∈ (Ioc 0 (3 * N)).filter Bad,
        (((width + h m + r * Δ : ℕ) : ℝ) / t + 1) := by
  have hrev := shifted_union_count_le_columns J hJ
    (fun m j => Bad m ∧ bufferedHit (t * j) (E m) r (K m) width (h m) Δ)
  apply hrev.trans
  rw [sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases hb : Bad m
  · simpa [hb] using bufferedHit_grid_card_le J t (E m) r (K m) width (h m) Δ ht
  · simp [hb]

theorem height_window_le_weight (t width h : ℕ) (ht : 0 < t)
    {w : ℝ} (hh : (h : ℝ) ≤ w) :
    ((width + h : ℕ) : ℝ) / t + 1 ≤ ((width : ℝ) / t + 1) * (1 + w) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hw : 0 ≤ w := (Nat.cast_nonneg h).trans hh
  have hdiv := div_le_self (Nat.cast_nonneg h) ht1
  have hwidth : 0 ≤ (width : ℝ) / t := div_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [Nat.cast_add, add_div]
  nlinarith

theorem trueHit_bad_count_le_weight {N : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j ≤ N)
    (t r width : ℕ) (ht : 0 < t) (E K F h : ℕ → ℕ) (Bad : ℕ → Prop)
    (w : ℕ → ℝ) (hw : ∀ m ∈ Ioc 0 (3 * N), (h m : ℝ) ≤ w m) :
    (((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J,
      Bad (n + j) ∧ trueHit (t * j) (E (n + j)) r (K (n + j))
        (F (n + j)) width (h (n + j)))).card : ℝ) ≤
      ((width : ℝ) / t + 1) *
        (∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + w m)) := by
  apply (trueHit_bad_count_le J hJ t r width ht E K F h Bad).trans
  rw [mul_sum]
  exact sum_le_sum fun m hm => height_window_le_weight t width (h m) ht
    (hw m (mem_filter.mp hm).1)

theorem bufferedHit_bad_count_le_weight {N : ℕ} (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j ≤ N) (t r width Δ : ℕ) (ht : 0 < t)
    (E K h : ℕ → ℕ) (Bad : ℕ → Prop)
    (w : ℕ → ℝ) (hw : ∀ m ∈ Ioc 0 (3 * N), (h m : ℝ) ≤ w m) :
    (((Ioc N (2 * N)).filter (fun n => ∃ j ∈ J,
      Bad (n + j) ∧ bufferedHit (t * j) (E (n + j)) r (K (n + j))
        width (h (n + j)) Δ)).card : ℝ) ≤
      (((width + r * Δ : ℕ) : ℝ) / t + 1) *
        (∑ m ∈ (Ioc 0 (3 * N)).filter Bad, (1 + w m)) := by
  apply (bufferedHit_bad_count_le J hJ t r width Δ ht E K h Bad).trans
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have hh := height_window_le_weight t (width + r * Δ) (h m) ht
    (hw m (mem_filter.mp hm).1)
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem small_branch_column_le (J : Finset ℕ) (t width E h u : ℕ)
    {c : ℝ} (hc : 2 ≤ c) (ht : 0 < t) (hu : (u : ℝ) ≤ c ^ h) :
    (∑ j ∈ J, if E + width + h < t * j then
      (u : ℝ) * c ^ E / c ^ (t * j) else 0) ≤ 1 / c ^ width := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hmul : c ^ width * (∑ j ∈ J, if E + width + h < t * j then
      (u : ℝ) * c ^ E / c ^ (t * j) else 0) ≤ 1 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ J, if E + width + h < t * j then
          1 / c ^ (t * j - (E + width + h)) else 0 := by
        apply sum_le_sum
        intro j hj
        by_cases hs : E + width + h < t * j
        · rw [if_pos hs, if_pos hs]
          have hh := small_tail_majorant (c := c) (u := (u : ℝ))
            (J := t * j) (E := E) (r := 0) (K := 0) (F := 0)
            (width := width) (h := h) (Δ := 0) hc1 hu (by simpa using hs) (by omega)
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hh
        · simp [hs]
      _ = ∑ j ∈ J.filter (fun j => E + width + h < t * j),
          1 / c ^ (t * j - (E + width + h)) := by rw [sum_filter]
      _ ≤ 1 := lattice_positive_tail_sum_le J t (E + width + h) hc ht
  exact (le_div_iff₀ (pow_pos hc0 width)).mpr (by simpa only [mul_comm] using hmul)

theorem small_bad_sum_reversal {N J : ℕ} (hJ : J ≤ N) (c t r width Δ : ℕ)
    (cut : ℝ) (hc : 2 ≤ c) (ht : 0 < t)
    (u E h F : ℕ → ℕ) (d : ℕ → Finset ℕ)
    (hu : ∀ m ∈ Ioc 0 (3 * N), u m ≤ c ^ h m) :
    (∑ n ∈ Ioc N (2 * N), aSmallBadSum c t r width Δ cut
      (fun j => u (n + j)) (fun j => E (n + j)) (fun j => h (n + j))
      (fun j => F (n + j)) (fun j => d (n + j)) J) ≤
      (((Ioc 0 (3 * N)).filter (fun m =>
        ¬(F m ≤ Δ ∧ (primeProduct (d m) : ℝ) ≤ cut))).card : ℝ) / (c : ℝ) ^ width := by
  let Bad : ℕ → Prop := fun m => ¬(F m ≤ Δ ∧ (primeProduct (d m) : ℝ) ≤ cut)
  let f : ℕ → ℕ → ℝ := fun m j =>
    if E m + r * (d m).card + r * F m + width + h m < t * j ∧ Bad m then
      (u m : ℝ) * (c : ℝ) ^ (E m + r * (d m).card + r * F m) / (c : ℝ) ^ (t * j)
    else 0
  have hcol (m : ℕ) (hm : m ∈ Ioc 0 (3 * N)) :
      (∑ j ∈ Ioc 0 J, f m j) ≤ if Bad m then 1 / (c : ℝ) ^ width else 0 := by
    by_cases hb : Bad m
    · simpa [f, hb] using small_branch_column_le (Ioc 0 J) t width
        (E m + r * (d m).card + r * F m) (h m) (u m)
        (c := (c : ℝ)) (by exact_mod_cast hc) ht (by exact_mod_cast hu m hm)
    · simp [f, hb]
  have hr := shifted_sum_le_column_budget (Ioc 0 J)
    (fun j hj => (mem_Ioc.mp hj).2.trans hJ) f
    (fun m => if Bad m then 1 / (c : ℝ) ^ width else 0)
    (fun m hm j hj => by dsimp [f]; split_ifs <;> positivity) hcol
  change (∑ n ∈ Ioc N (2 * N), ∑ j ∈ Ioc 0 J, f (n + j) j) ≤ _
  apply hr.trans_eq
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  ring

end LambertDigits.Digits.Foundation.Resonant
