import LambertDigits.Divisors.FiniteCoupling
import LambertDigits.Divisors.Definitions

/-! # Uniform conditional moments of finite divisor tails

For `thm:pisot-large-divisors`, simultaneous divisor domination
gives the exact factor D, independently of the conditioning modulus.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- The whole positive divisor tail between two finite cutoffs on a residue ring. -/
def residueTail (c : ℕ → ℤ) (R T Q : ℕ) (z : ZMod Q) : ℝ :=
  ∑ a ∈ Ioc R T, if a ∣ z.val then |(c a : ℝ)| else 0

/-- Every finite positive divisor tail is nonnegative. -/
theorem residueTail_nonneg (c : ℕ → ℤ) (R T Q : ℕ) (z : ZMod Q) :
    0 ≤ residueTail c R T Q z := by
  apply sum_nonneg
  intro a ha
  split_ifs <;> positivity

/-- Simultaneous indicator domination preserves the entire divisor sum. -/
theorem residueTail_mono_of_divisibility
    (c : ℕ → ℤ) (R T Q : ℕ) (z w : ZMod Q)
    (hdiv : ∀ a ∈ Ioc R T, a ∣ z.val → a ∣ w.val) :
    residueTail c R T Q z ≤ residueTail c R T Q w := by
  apply sum_le_sum
  intro a ha
  by_cases hz : a ∣ z.val
  · rw [if_pos hz, if_pos (hdiv a ha hz)]
  · rw [if_neg hz]
    split_ifs <;> positivity

/-- A positive integer representative contains every term of a finite residue tail. -/
theorem residueTail_natCast_le
    (c : ℕ → ℤ) (R T Q : ℕ) [NeZero Q]
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    {n : ℕ} (hn : 0 < n) :
    residueTail c R T Q (n : ZMod Q) ≤ positiveDivisorTail c R n := by
  calc
    residueTail c R T Q (n : ZMod Q) =
        ∑ a ∈ (Ioc R T).filter (fun a => a ∣ n),
          if R < a then |(c a : ℝ)| else 0 := by
      rw [residueTail, sum_filter]
      apply sum_congr rfl
      intro a ha
      obtain ⟨haR, haT⟩ := mem_Ioc.mp ha
      simp only [dvd_natCast_val_iff (hperiod a (by omega) haT) n, if_pos haR]
    _ ≤ positiveDivisorTail c R n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2, hn.ne'⟩
      · intro a ha hnot
        split_ifs <;> positivity

/-- The mean on positive multiples of D costs at most D times a prefix bound. -/
theorem residueTail_multiple_moment_le
    (c : ℕ → ℤ) (R T Q D : ℕ) [NeZero Q]
    (hD : 0 < D) (α t : ℝ) (hα : 0 ≤ α)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (hprefix : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t * N) :
    LambertDigits.Thin.finiteMean univ
      (fun w : ZMod Q => (residueTail c R T Q ((D : ZMod Q) * w)) ^ α)
      ≤ (D : ℝ) * t := by
  rw [finiteMean_zmod_eq_sum_Icc]
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  apply (div_le_iff₀ hQ).mpr
  calc
    (∑ w ∈ Icc 1 Q,
        (residueTail c R T Q ((D : ZMod Q) * (w : ZMod Q))) ^ α) ≤
        ∑ w ∈ Icc 1 Q, (positiveDivisorTail c R (D * w)) ^ α := by
      apply sum_le_sum
      intro w hw
      have hwpos : 0 < w := (mem_Icc.mp hw).1
      rw [← Nat.cast_mul]
      exact Real.rpow_le_rpow (residueTail_nonneg _ _ _ _ _)
        (residueTail_natCast_le c R T Q hperiod (mul_pos hD hwpos)) hα
    _ = ∑ n ∈ (Icc 1 Q).image (fun w : ℕ => D * w),
          (positiveDivisorTail c R n) ^ α := by
      symm
      apply sum_image
      intro a ha b hb he
      exact Nat.eq_of_mul_eq_mul_left hD he
    _ ≤ ∑ n ∈ Icc 1 (D * Q), (positiveDivisorTail c R n) ^ α := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
        obtain ⟨hw1, hwQ⟩ := mem_Icc.mp hw
        exact mem_Icc.mpr ⟨mul_pos hD hw1, Nat.mul_le_mul_left D hwQ⟩
      · intro n hn hnot
        exact Real.rpow_nonneg (positiveDivisorTail_nonneg c R n) α
    _ ≤ t * (D * Q : ℕ) := hprefix (D * Q)
    _ = (D : ℝ) * t * Q := by push_cast; ring

/-- `eq:pisot-residue-moment`: a conditional whole-tail moment
is bounded by D times the supplied uniform prefix control, independently
of M, Q and the finite upper cutoff.
-/
theorem residueClass_tail_moment_le
    {M Q D : ℕ} [NeZero M] [NeZero Q]
    (hMQ : M ∣ Q) (hD : 0 < D) (r : ZMod M)
    (hgD : Nat.gcd r.val M ∣ D)
    (c : ℕ → ℤ) (R T : ℕ) (α t : ℝ) (hα : 0 ≤ α)
    (hperiod : ∀ a : ℕ, 0 < a → a ≤ T → a ∣ Q)
    (hprefix : ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n) ^ α) ≤ t * N) :
    LambertDigits.Thin.finiteMean
      (univ.filter fun z : ZMod Q => ZMod.castHom hMQ (ZMod M) z = r)
      (fun z => (residueTail c R T Q z) ^ α) ≤ (D : ℝ) * t := by
  obtain ⟨C, hC, hdom⟩ := simultaneous_divisor_coupling hMQ hD r hgD
  rw [← finiteMean_affine_residueClass hMQ r C hC]
  calc
    LambertDigits.Thin.finiteMean univ
        (fun w : ZMod Q => (residueTail c R T Q (C + (M : ZMod Q) * w)) ^ α) ≤
        LambertDigits.Thin.finiteMean univ
          (fun w : ZMod Q => (residueTail c R T Q ((D : ZMod Q) * w)) ^ α) := by
      apply LambertDigits.Thin.finiteMean_mono
      intro w hw
      apply Real.rpow_le_rpow (residueTail_nonneg _ _ _ _ _)
        (residueTail_mono_of_divisibility c R T Q _ _ ?_) hα
      intro a ha
      obtain ⟨haR, haT⟩ := mem_Ioc.mp ha
      exact hdom a (hperiod a (by omega) haT) w
    _ ≤ (D : ℝ) * t :=
      residueTail_multiple_moment_le c R T Q D hD α t hα hperiod hprefix

#print axioms residueTail_nonneg
#print axioms residueTail_mono_of_divisibility
#print axioms residueTail_natCast_le
#print axioms residueTail_multiple_moment_le
#print axioms residueClass_tail_moment_le

end LambertDigits.Divisors
