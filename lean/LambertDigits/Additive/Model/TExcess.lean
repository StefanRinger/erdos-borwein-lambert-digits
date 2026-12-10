import LambertDigits.Additive.Model.TMomentElementary
import LambertDigits.Additive.Model.Assumptions

/-!
# Excess balance and passage to all real scales

The two adapters are general: a restricted fiber count is compared with
the empty cells of the full fiber; a positive natural-density count of
multiple representations gives the required real-scale threshold form.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

theorem sum_eq_excess_add_support (s : Finset ℕ) (q : ℕ → ℕ) :
    (∑ m ∈ s, (q m : ℝ)) = (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) +
      ((s.filter (fun m => q m ≠ 0)).card : ℝ) := by
  have hpoint (m : ℕ) : (q m : ℝ) =
      ((q m - 1 : ℕ) : ℝ) + if q m ≠ 0 then 1 else 0 := by
    cases h : q m with
    | zero => simp
    | succ n => simp
  calc
    _ = ∑ m ∈ s, (((q m - 1 : ℕ) : ℝ) + if q m ≠ 0 then 1 else 0) :=
      sum_congr rfl (fun m _ => hpoint m)
    _ = _ := by rw [sum_add_distrib, sum_boole]

/-- Restricted first moment is at most its excess plus the number of
nonempty full fibers. All terms are real, including the subtraction. -/
theorem sum_le_excess_add_sub_V (w q : ℕ → ℕ)
    (hdom : ∀ m : ℕ, q m ≤ H w m) (N : ℕ) :
    (∑ m ∈ Icc 1 N, (q m : ℝ)) ≤
      (∑ m ∈ Icc 1 N, ((q m - 1 : ℕ) : ℝ)) + (N : ℝ) - (V w (N : ℝ) : ℝ) := by
  let s := Icc 1 N
  have hsupport : ((s.filter (fun m => q m ≠ 0)).card : ℝ) ≤
      ((s.filter (fun m => H w m ≠ 0)).card : ℝ) := by
    exact_mod_cast card_le_card (show s.filter (fun m => q m ≠ 0) ⊆
      s.filter (fun m => H w m ≠ 0) from fun m hm => by
        obtain ⟨hms, hq⟩ := mem_filter.mp hm
        apply mem_filter.mpr
        refine ⟨hms, ?_⟩
        intro hzero
        have hqzero : q m = 0 := Nat.eq_zero_of_le_zero (hzero ▸ hdom m)
        exact hq hqzero)
  have hcountsNat : (s.filter (fun m => H w m = 0)).card +
      (s.filter (fun m => H w m ≠ 0)).card = N := by
    simpa only [s, Nat.card_Icc, Nat.add_sub_cancel_right] using
      (card_filter_add_card_filter_not (s := s) (fun m => H w m = 0))
  have hcounts : ((s.filter (fun m => H w m = 0)).card : ℝ) +
      ((s.filter (fun m => H w m ≠ 0)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hcountsNat
  have hV : V w (N : ℝ) = (s.filter (fun m => H w m = 0)).card := by
    unfold V LambertDigits.Arithmetic.Model.prefixCount
    rw [Nat.floor_natCast]
    congr 1
    ext m
    simp only [s, mem_filter]
  rw [sum_eq_excess_add_support, hV]
  change (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) +
    ((s.filter (fun m => q m ≠ 0)).card : ℝ) ≤
      (∑ m ∈ s, ((q m - 1 : ℕ) : ℝ)) + (N : ℝ) -
        ((s.filter (fun m => H w m = 0)).card : ℝ)
  linarith

/-- Positive natural-prefix density of multiple heights implies the
literal endpoint statement for all sufficiently large real scales. -/
theorem multiple_positive_of_nat (w : ℕ → ℕ)
    (hNat : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      c * N ≤ (((Icc 1 N).filter (fun m => 2 ≤ H w m)).card : ℝ)) :
    multiplePositive w := by
  obtain ⟨c, hc, N0, _hN0, hbound⟩ := hNat
  refine ⟨c / 2, by positivity, max 2 ((N0 : ℝ) + 1), ?_, ?_⟩
  · exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  · intro x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxN : (N0 : ℝ) + 1 ≤ x := (le_max_right _ _).trans hx
    have hfloorN : N0 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
    have hfloor : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one x
      linarith
    have hMtwo : Mtwo w x =
        ((Icc 1 ⌊x⌋₊).filter (fun m => 2 ≤ H w m)).card := by
      unfold Mtwo LambertDigits.Arithmetic.Model.prefixCount
      congr 1
      ext m
      simp only [mem_filter]
    rw [hMtwo]
    calc
      (c / 2) * x = c * (x / 2) := by ring
      _ ≤ c * (⌊x⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hfloor hc.le
      _ ≤ _ := hbound ⌊x⌋₊ hfloorN

#print axioms sum_eq_excess_add_support
#print axioms sum_le_excess_add_sub_V
#print axioms multiple_positive_of_nat

end LambertDigits.Additive.Model
