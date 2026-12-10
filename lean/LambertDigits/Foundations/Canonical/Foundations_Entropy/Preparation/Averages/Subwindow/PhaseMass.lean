import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.PhaseCoefficients
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Arithmetic.Orbit
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseSeries

/-! # Absolute mass and reindexing of subwindow phases

Each corner contributes a geometric series on an injective arithmetic sequence.
Its total weight is exactly `1 / (B - 1)`. This proves summability of the actual
phase coefficients and the `T F` mass budget required in Lemmas.
-/

open Finset

namespace LambertDigits.Averages

/-- A corner's natural shift sequence is injective.
-/
theorem cornerShift_toNat_injective {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) (s : ℤ) :
    Function.Injective (fun j : ℕ => (cornerShift c s j).toNat) := by
  intro i j hij
  have hi : ((cornerShift c s i).toNat : ℤ) = cornerShift c s i :=
    Int.toNat_of_nonneg (by linarith [cornerShift_pos c s i])
  have hj : ((cornerShift c s j).toNat : ℤ) = cornerShift c s j :=
    Int.toNat_of_nonneg (by linarith [cornerShift_pos c s j])
  have hshift : cornerShift c s i = cornerShift c s j := by
    simpa only [hi, hj] using congrArg (fun n : ℕ => (n : ℤ)) hij
  have hd : (c.divisor : ℤ) ≠ 0 := by exact_mod_cast c.divisor_pos.ne'
  dsimp only [cornerShift] at hshift
  have hmul := mul_left_cancel₀ hd (add_left_cancel hshift)
  exact Nat.succ.inj (by exact_mod_cast hmul)

/-- Outside a corner's shift sequence its geometric weight is zero.
-/
theorem cornerPhaseWeight_eq_zero_of_notMem_range {D W ℓ : ℕ} (B : ℝ)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (r : ℕ)
    (hr : r ∉ Set.range (fun j : ℕ => (cornerShift c s j).toNat)) :
    cornerPhaseWeight B c s r = 0 := by
  apply if_neg
  intro hsupp
  obtain ⟨j, hj⟩ := (cornerPhaseWeight_support_iff c s r).mp hsupp
  exact hr ⟨j, by change (cornerShift c s j).toNat = r; rw [hj]; simp⟩

/-- The geometric corner weights are nonnegative.
-/
theorem cornerPhaseWeight_nonneg {D W ℓ : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (r : ℕ) : 0 ≤ cornerPhaseWeight B c s r := by
  unfold cornerPhaseWeight
  split_ifs <;> positivity

/-- Each corner has total geometric mass exactly `1/(B-1)`.
-/
theorem hasSum_cornerPhaseWeight {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (c : SubwindowCorner D W ℓ) (s : ℤ) :
    HasSum (cornerPhaseWeight (B : ℝ) c s) (1 / ((B : ℝ) - 1)) := by
  apply (cornerShift_toNat_injective c s).hasSum_iff
    (cornerPhaseWeight_eq_zero_of_notMem_range (B : ℝ) c s) |>.mp
  have h := (summable_one_div_base_pow hB).hasSum
  rw [tsum_one_div_base_pow hB] at h
  simpa only [Function.comp_def,
    cornerPhaseWeight_cornerShift (B := (B : ℝ))
      (by exact_mod_cast (by omega : 0 < B))] using h

/-- The actual coefficient sequence in Lemma is summable.
-/
theorem summable_subwindowPhaseCoefficient {D W ℓ B : ℕ} (hB : 2 ≤ B) (s : ℤ)
    (a : SubwindowCorner D W ℓ → ℤ) : Summable (subwindowPhaseCoefficient (B : ℝ) s a) := by
  exact summable_sum (fun c _ => (hasSum_cornerPhaseWeight hB c s).summable.mul_left (a c : ℝ))

/-- The absolute mass of the actual coefficient sequence is bounded by the
sum of the absolute Fourier coefficients divided by `B-1`.
-/
theorem tsum_abs_subwindowPhaseCoefficient_le_div {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) :
    (∑' r, |subwindowPhaseCoefficient (B : ℝ) s a r|) ≤
      (∑ c, |(a c : ℝ)|) / ((B : ℝ) - 1) := by
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hmajor (c : SubwindowCorner D W ℓ) :
      Summable (fun r => |(a c : ℝ)| * cornerPhaseWeight (B : ℝ) c s r) :=
    (hasSum_cornerPhaseWeight hB c s).summable.mul_left _
  calc
    (∑' r, |subwindowPhaseCoefficient (B : ℝ) s a r|)
        ≤ ∑' r, ∑ c, |(a c : ℝ)| * cornerPhaseWeight (B : ℝ) c s r := by
      apply Summable.tsum_le_tsum _ (summable_subwindowPhaseCoefficient hB s a).abs
        (summable_sum (fun c _ => hmajor c))
      intro r
      calc
        |subwindowPhaseCoefficient (B : ℝ) s a r|
            ≤ ∑ c, |(a c : ℝ) * cornerPhaseWeight (B : ℝ) c s r| := abs_sum_le_sum_abs _ _
        _ = _ := by
          apply sum_congr rfl
          intro c _
          rw [abs_mul, abs_of_nonneg (cornerPhaseWeight_nonneg hB0 c s r)]
    _ = ∑ c, |(a c : ℝ)| * (1 / ((B : ℝ) - 1)) := by
      rw [Summable.tsum_finsetSum (fun c _ => hmajor c)]
      apply sum_congr rfl
      intro c _
      rw [tsum_mul_left, (hasSum_cornerPhaseWeight hB c s).tsum_eq]
    _ = _ := by rw [← sum_mul]; ring

/-- Since `B≥2`, no corner contributes more than its absolute Fourier weight
to the total phase mass.
-/
theorem tsum_abs_subwindowPhaseCoefficient_le {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) :
    (∑' r, |subwindowPhaseCoefficient (B : ℝ) s a r|) ≤ ∑ c, |(a c : ℝ)| := by
  apply (tsum_abs_subwindowPhaseCoefficient_le_div hB s a).trans
  apply div_le_self (sum_nonneg (fun _ _ => abs_nonneg _))
  have h : (2 : ℝ) ≤ B := by exact_mod_cast hB
  linarith

/-- The `T F` coefficient budget is independent of the progression modulus
and sample size, as required in Lemma and Proposition.
-/
theorem tsum_abs_subwindowPhaseCoefficient_le_card_mul {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (s : ℤ) (a : SubwindowCorner D W ℓ → ℤ) (F : ℝ)
    (ha : ∀ c, |(a c : ℝ)| ≤ F) :
    (∑' r, |subwindowPhaseCoefficient (B : ℝ) s a r|) ≤
      (subwindowCornerCount D W ℓ : ℝ) * F := by
  apply (tsum_abs_subwindowPhaseCoefficient_le hB s a).trans
  calc
    ∑ c, |(a c : ℝ)| ≤ ∑ _c : SubwindowCorner D W ℓ, F :=
      sum_le_sum (fun c _ => ha c)
    _ = _ := by simp [subwindowCornerCount]

/-- Reindexing a corner weight against any observable recovers the original
geometric digit-tail sum. This is the exact phase-reconstruction bridge in
Lemma and Proposition.
-/
theorem tsum_cornerPhaseWeight_mul {D W ℓ B : ℕ} (hB : 2 ≤ B)
    (c : SubwindowCorner D W ℓ) (s : ℤ) (X : ℕ → ℝ) :
    (∑' r, cornerPhaseWeight (B : ℝ) c s r * X r) =
      ∑' j : ℕ, X (cornerShift c s j).toNat / (B : ℝ) ^ (j + 1) := by
  have hsupport : Function.support (fun r => cornerPhaseWeight (B : ℝ) c s r * X r) ⊆
      Set.range (fun j : ℕ => (cornerShift c s j).toNat) := by
    intro r hr
    by_contra hnot
    change cornerPhaseWeight (B : ℝ) c s r * X r ≠ 0 at hr
    exact hr (by rw [cornerPhaseWeight_eq_zero_of_notMem_range (B : ℝ) c s r hnot,
      zero_mul])
  rw [← (cornerShift_toNat_injective c s).tsum_eq hsupport]
  apply tsum_congr
  intro j
  rw [cornerPhaseWeight_cornerShift (B := (B : ℝ))
      (by exact_mod_cast (by omega : 0 < B))]
  ring

end LambertDigits.Averages
