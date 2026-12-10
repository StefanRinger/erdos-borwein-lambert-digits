import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AExceptionalFubini

/-! # Intrinsic reversal for an arbitrary weighted exponent

the small exceptional branch uses the actual total
weighted exponent of each integer. The column bound depends only on
that integer, so its bad-set budget has no shift-count factor.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
namespace LambertDigits.MultiValue.Model.Resonant

/-- a coefficient-height geometric column remains
valid for every weighted exponent, with an arbitrary intrinsic bad set.
-/
theorem small_weighted_sum_reversal {N J : ℕ} (hJ : J ≤ N)
    (c t width : ℕ) (hc : 2 ≤ c) (ht : 0 < t)
    (u E h : ℕ → ℕ) (Bad : ℕ → Prop) [DecidablePred Bad]
    (hu : ∀ m ∈ Ioc 0 (3 * N), u m ≤ c ^ h m) :
    (∑ n ∈ Ioc N (2 * N), ∑ j ∈ Ioc 0 J,
      if E (n + j) + width + h (n + j) < t * j ∧ Bad (n + j) then
        (u (n + j) : ℝ) * (c : ℝ) ^ E (n + j) / (c : ℝ) ^ (t * j)
      else 0) ≤
      (((Ioc 0 (3 * N)).filter Bad).card : ℝ) / (c : ℝ) ^ width := by
  let f : ℕ → ℕ → ℝ := fun m j =>
    if E m + width + h m < t * j ∧ Bad m then
      (u m : ℝ) * (c : ℝ) ^ E m / (c : ℝ) ^ (t * j) else 0
  have hcol (m : ℕ) (hm : m ∈ Ioc 0 (3 * N)) :
      (∑ j ∈ Ioc 0 J, f m j) ≤ if Bad m then 1 / (c : ℝ) ^ width else 0 := by
    by_cases hb : Bad m
    · simpa only [f, hb, and_true, if_true] using
        small_branch_column_le (Ioc 0 J) t width (E m) (h m) (u m)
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

end LambertDigits.MultiValue.Model.Resonant
