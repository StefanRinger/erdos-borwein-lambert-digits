import LambertDigits.Additive.Model.FiberComparison
import LambertDigits.Additive.Model.TameWindowPositions

/-! # Finite two-sided truncation bounds for complete count windows -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model LambertDigits.Additive.Model.TameModel
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: lem:additive-shift-truncation (Lemma 4.2), a bounded window
test changes only at coordinates whose full representation count changes. -/
theorem windowTestDifferenceBound (w f : ℕ → ℕ) (R : ℕ)
    (theta : Fin R → ℝ) (m : ℕ) :
    ‖test_f w R theta m - test_f f R theta m‖ ≤
      2 * ∑ j : Fin R,
        if H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)) then (1 : ℝ) else 0 := by
  by_cases h : ∀ j : Fin R, H w (m + (j.val + 1)) = H f (m + (j.val + 1))
  · have heq : test_f w R theta m = test_f f R theta m := by
      apply congrArg (LambertDigits.Poisson.Hits.windowVectorTest theta)
      exact funext h
    rw [heq, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hsum : (1 : ℝ) ≤ ∑ j : Fin R,
        if H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)) then (1 : ℝ) else 0 := by
      have hh := single_le_sum
        (f := fun j : Fin R =>
          if H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)) then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ j)
      simpa only [if_pos hj] using hh
    have hn := norm_sub_le (test_f w R theta m) (test_f f R theta m)
    rw [norm_test_f, norm_test_f] at hn
    linarith

/-- Paper: lem:additive-shift-truncation (Lemma 4.2), each shifted
disagreement is charged to a distinct positive target in one prefix. -/
theorem shiftedDisagreementCountLe (w f : ℕ → ℕ) (A B R j : ℕ) (hj : j < R) :
    ((Ioc A B).filter (fun m => H w (m + (j + 1)) ≠ H f (m + (j + 1)))).card ≤
      ((Icc 1 (B + R)).filter (fun m => H w m ≠ H f m)).card := by
  apply card_le_card_of_injOn (fun m => m + (j + 1))
  · intro m hm
    obtain ⟨hm, hneq⟩ := mem_filter.mp hm
    change m + (j + 1) ∈ (Icc 1 (B + R)).filter (fun m => H w m ≠ H f m)
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hneq⟩
    have hmB := (mem_Ioc.mp hm).2
    omega
  · intro a _ b _ hab
    exact Nat.add_right_cancel hab

/-- Paper: lem:additive-shift-truncation (Lemma 4.2), the finite
characteristic-window error before the real-scale limit is taken. -/
theorem truncationWindowMeanBound (w f : ℕ → ℕ) (P k R : ℕ)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = f n)
    (theta : Fin R → ℝ) {Y : ℝ} (hY : 0 < Y) :
    ‖LambertDigits.Digits.Laws.scaleMean (test_f w R theta) Y -
        LambertDigits.Digits.Laws.scaleMean (test_f f R theta) Y‖ ≤
      4 * (R : ℝ) * ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) * Delta P k / Y := by
  have hsum (j : Fin R) :
      (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        if H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)) then (1 : ℝ) else 0) ≤
          2 * ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) * Delta P k := by
    have hcard := shiftedDisagreementCountLe w f ⌊Y⌋₊ ⌊2 * Y⌋₊ R j.val j.isLt
    have hc : (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m => H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)))).card : ℝ) ≤
        (((Icc 1 (⌊2 * Y⌋₊ + R)).filter (fun m => H w m ≠ H f m)).card : ℝ) := by
      exact_mod_cast hcard
    have hp := H_disagreement_prefix_le w f P k hagree
      (x := ((⌊2 * Y⌋₊ + R : ℕ) : ℝ)) (Nat.cast_nonneg _)
    simp only [LambertDigits.Arithmetic.Model.prefixCount, Nat.floor_natCast] at hp
    calc
      _ ≤ (((Icc 1 (⌊2 * Y⌋₊ + R)).filter (fun m => H w m ≠ H f m)).card : ℝ) := by
        simpa only [sum_boole] using hc
      _ ≤ _ := by
        convert hp using 1 <;> simp
  unfold LambertDigits.Digits.Laws.scaleMean
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
    ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hY.le
  calc
    ‖∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, (test_f w R theta m - test_f f R theta m)‖ ≤
        ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          ‖test_f w R theta m - test_f f R theta m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        2 * ∑ j : Fin R,
          if H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)) then (1 : ℝ) else 0 :=
      sum_le_sum (fun m _ => windowTestDifferenceBound w f R theta m)
    _ = 2 * ∑ j : Fin R, ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        if H w (m + (j.val + 1)) ≠ H f (m + (j.val + 1)) then (1 : ℝ) else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _j : Fin R, 2 * ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) * Delta P k :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hsum j)) (by norm_num)
    _ = 4 * (R : ℝ) * ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) * Delta P k := by
      simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Paper: lem:additive-shift-truncation (Lemma 4.2), a uniform bound for
all Fourier parameters once the scale dominates the fixed window length. -/
theorem truncationWindowMeanUniformBound (w f : ℕ → ℕ) (P k R : ℕ)
    (hagree : ∀ n : ℕ, n ≠ 0 → ¬ Wild P k n → w n = f n)
    (theta : Fin R → ℝ) {Y : ℝ} (hY : 1 ≤ Y) (hRY : (R : ℝ) ≤ Y) :
    ‖LambertDigits.Digits.Laws.scaleMean (test_f w R theta) Y -
        LambertDigits.Digits.Laws.scaleMean (test_f f R theta) Y‖ ≤
      12 * (R : ℝ) * Delta P k := by
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hN : ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) ≤ 3 * Y := by
    rw [Nat.cast_add]
    have hfloor := Nat.floor_le (show 0 ≤ 2 * Y by positivity)
    linarith
  have hratio : ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) / Y ≤ 3 :=
    (div_le_iff₀ hYpos).mpr (by nlinarith)
  have hDelta : 0 ≤ Delta P k := LambertDigits.Binary.badTypeError_nonneg P k
  calc
    _ ≤ 4 * (R : ℝ) * ((⌊2 * Y⌋₊ + R : ℕ) : ℝ) * Delta P k / Y :=
      truncationWindowMeanBound w f P k R hagree theta hYpos
    _ = (4 * (R : ℝ) * Delta P k) *
        (((⌊2 * Y⌋₊ + R : ℕ) : ℝ) / Y) := by ring
    _ ≤ (4 * (R : ℝ) * Delta P k) * 3 :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg (by positivity) hDelta)
    _ = 12 * (R : ℝ) * Delta P k := by ring

end LambertDigits.Additive

#print axioms LambertDigits.Additive.windowTestDifferenceBound
#print axioms LambertDigits.Additive.shiftedDisagreementCountLe
#print axioms LambertDigits.Additive.truncationWindowMeanBound
#print axioms LambertDigits.Additive.truncationWindowMeanUniformBound
