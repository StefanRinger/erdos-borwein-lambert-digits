import LambertDigits.NumberFields.Galois.ResonanceEmptyLists
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max

/-! the sharp read-fibre bound for actual merged cells.
Provenance: choice-of-height and encoding adapters from
LambertDigits.NumberFields.Galois/ResonanceEmptyLists.lean, raw_read_fiber_card_le and read_fiber_card_le.
The minimum-read argument and sharp ceiling bound are new.
No existing source or statement has been changed.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois

/-- Paper: eq:arith-merged-antipin (Equation B.48), the actual whole-height
read fibre has at most ceil(r/t) elements. -/
theorem rawMergedReadFiberCardLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop)
    (u a h : ℕ) (T : Finset ℕ) :
    (T.filter (fun y => (a, h) ∈
      EmptyLists.rawList r t ds x₀ ell L s κ keep u y)).card ≤
      Nat.ceil ((r : ℝ) / t) := by
  let H := T.filter (fun y => (a, h) ∈
    EmptyLists.rawList r t ds x₀ ell L s κ keep u y)
  let hStar := Nat.ceil ((r : ℝ) / t)
  change H.card ≤ hStar
  by_cases hH : H.Nonempty
  · have hex (y : ℕ) (hy : y ∈ H) : ∃ z,
        (a, z) ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y ∧
          coverIndex r z = h :=
      EmptyLists.mem_rawList_iff.mp (mem_filter.mp hy).2
    let z (y : ℕ) : ℕ := if hy : y ∈ H then Classical.choose (hex y hy) else 0
    have hz (y : ℕ) (hy : y ∈ H) :
        (a, z y) ∈ PureLists.rawList r t ds x₀ ell L s κ keep u y ∧
          coverIndex r (z y) = h := by
      dsimp only [z]
      rw [dif_pos hy]
      exact Classical.choose_spec (hex y hy)
    have hland (y : ℕ) (hy : y ∈ H) :
        z y + t * y + κ a u = r * positionsIndex a s u := by
      obtain ⟨_, ha, _, _, j, _, _, hju, hj⟩ :=
        PureLists.mem_rawList_iff.mp (hz y hy).1
      rwa [← positions_index_eq (hpos a ha) hju] at hj
    have hrest (y : ℕ) (hy : y ∈ H) :
        r * h = z y + remainderShift r (z y) := by
      have hh := mul_cover_index_eq_remainder_shift hr (Nat.ModEq.refl (z y))
      rwa [(hz y hy).2] at hh
    let y₀ := H.min' hH
    have hy₀ : y₀ ∈ H := H.min'_mem hH
    have hspan (y : ℕ) (hy : y ∈ H) : t * (y - y₀) < r := by
      have hymin : y₀ ≤ y := H.min'_le y hy
      have hmul : t * (y - y₀) + t * y₀ = t * y := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hymin]
      have hyland := hland y hy
      have hminland := hland y₀ hy₀
      have hyrest := hrest y hy
      have hminrest := hrest y₀ hy₀
      have hlt := remainder_shift_lt hr (z y)
      nlinarith
    have hrceil : r ≤ t * hStar := by
      have htR : (0 : ℝ) < t := by exact_mod_cast ht
      have hh : (r : ℝ) ≤ (hStar : ℝ) * t :=
        (div_le_iff₀ htR).mp (Nat.le_ceil ((r : ℝ) / t))
      have hh' : (r : ℝ) ≤ (t : ℝ) * hStar := by simpa only [mul_comm] using hh
      exact_mod_cast hh'
    have hcard : H.card ≤ (Finset.range hStar).card := by
      apply Finset.card_le_card_of_injOn (fun y => y - y₀)
      · intro y hy
        apply Finset.mem_range.mpr
        by_contra hn
        have hm := Nat.mul_le_mul_left t (Nat.le_of_not_gt hn)
        exact (not_lt_of_ge (hrceil.trans hm)) (hspan y hy)
      · intro y hy y' hy' he
        change y - y₀ = y' - y₀ at he
        have hymin : y₀ ≤ y := H.min'_le y hy
        have hymin' : y₀ ≤ y' := H.min'_le y' hy'
        omega
    simpa only [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH, Finset.card_empty]
    exact Nat.zero_le _

/-- Paper: eq:arith-merged-antipin (Equation B.48), the sharp read-fibre
bound after the unchanged finite whole-height encoding. -/
theorem mergedReadFiberCardLe {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    {ds : Finset ℕ} (hpos : ∀ a ∈ ds, 0 < a)
    (x₀ ell L s : ℕ) (κ : ℕ → ℕ → ℕ) (keep : ℕ → Prop)
    (u : ℕ) (a : Fin (ds.card * (ell - x₀))) (T : Finset ℕ) :
    (T.filter (fun y => a ∈
      EmptyLists.list r t ds x₀ ell L s κ keep u y)).card ≤
      Nat.ceil ((r : ℝ) / t) := by
  simp only [EmptyLists.list, mem_encode_list_iff]
  exact rawMergedReadFiberCardLe hr ht hpos x₀ ell L s κ keep u
    (((cellsEncoding ds x₀ ell).symm a).val.1)
    (((cellsEncoding ds x₀ ell).symm a).val.2) T

#print axioms rawMergedReadFiberCardLe
#print axioms mergedReadFiberCardLe
end LambertDigits.Foundations.Analytic
