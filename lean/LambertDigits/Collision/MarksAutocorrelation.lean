import LambertDigits.Collision.PeriodicKernelLattice

/-!
# The actual periodic mark pair weight

The parameter K and hence
the modulus are fixed before the scale limit. The full period average
of the autocorrelation is exactly the square of the already defined
`periodicClassDensity`. Positive representatives `1,...,q` agree with
the counting convention.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

private instance markPeriod_neZero (K : ℕ) : NeZero (LambertDigits.Digits.Laws.markPeriod K) :=
  ⟨(LambertDigits.Digits.Laws.markPeriod_pos K).ne'⟩

/-- The finite residue class set has canonical representatives 0,...,q-1. -/
theorem sum_zmod_eq_sum_fin {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) :
    (∑ a : ZMod q, f a) = ∑ a : Fin q, f (a.val : ZMod q) := by
  have hinj : Function.Injective (fun a : Fin q => (a.val : ZMod q)) := by
    intro a b hab
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt]
      using congrArg ZMod.val hab
  have hsurj : Function.Surjective (fun a : Fin q => (a.val : ZMod q)) := by
    intro a
    exact ⟨⟨a.val, ZMod.val_lt a⟩, ZMod.natCast_zmod_val a⟩
  exact (Fintype.sum_bijective _ ⟨hinj, hsurj⟩ _ _ (fun a => rfl)).symm

/-- The periodic mark test on positive representatives. -/
def marksResiduesTest (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (a : ZMod (LambertDigits.Digits.Laws.markPeriod K)) : ℝ :=
  if LambertDigits.Digits.Laws.periodicMark K (a.val + 1) % 2 ^ R = γ.val.val then 1 else 0

theorem marks_residues_test_nonneg (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (a : ZMod (LambertDigits.Digits.Laws.markPeriod K)) : 0 ≤ marksResiduesTest K R γ a := by
  unfold marksResiduesTest
  positivity

theorem marks_residues_test_le_one (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (a : ZMod (LambertDigits.Digits.Laws.markPeriod K)) : marksResiduesTest K R γ a ≤ 1 := by
  unfold marksResiduesTest
  split_ifs <;> norm_num

theorem marks_residues_test_nat_cast (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (n : ℕ) :
    marksResiduesTest K R γ (n : ZMod (LambertDigits.Digits.Laws.markPeriod K)) =
      if LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val then 1 else 0 := by
  have hp : Function.Periodic (fun n => LambertDigits.Digits.Laws.periodicMark K (n + 1))
      (LambertDigits.Digits.Laws.markPeriod K) := by
    intro n
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      LambertDigits.Digits.Laws.periodicMark_periodic K (n + 1)
  unfold marksResiduesTest
  rw [ZMod.val_natCast, hp.map_mod_nat]

theorem marks_residues_test_mean (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    (LambertDigits.Digits.Laws.markPeriod K : ℝ)⁻¹ *
      (∑ a : ZMod (LambertDigits.Digits.Laws.markPeriod K), marksResiduesTest K R γ a) =
        periodicClassDensity K R γ := by
  rw [sum_zmod_eq_sum_fin]
  simp_rw [marks_residues_test_nat_cast]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    if LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val then (1 : ℝ) else 0)]
  simp only [Finset.sum_boole]
  unfold periodicClassDensity
  rw [Nat.count_eq_card_filter_range]
  ring

def marksAutocorrelationReal (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℤ) : ℝ :=
  (LambertDigits.Digits.Laws.markPeriod K : ℝ)⁻¹ *
    ∑ a : ZMod (LambertDigits.Digits.Laws.markPeriod K),
      marksResiduesTest K R γ a * marksResiduesTest K R γ (a + (b : ZMod _))

/-- The complex embedding of the real nonnegative pair weight. -/
def marksAutocorrelation (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℤ) : ℂ :=
  (marksAutocorrelationReal K R γ b : ℂ)

theorem marks_autocorrelation_real_nonneg (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b : ℤ) : 0 ≤ marksAutocorrelationReal K R γ b := by
  apply mul_nonneg (by positivity)
  exact sum_nonneg (fun a ha => mul_nonneg (marks_residues_test_nonneg K R γ a)
    (marks_residues_test_nonneg K R γ _))

theorem marks_autocorrelation_real_le_one (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b : ℤ) : marksAutocorrelationReal K R γ b ≤ 1 := by
  have hq : (0 : ℝ) < LambertDigits.Digits.Laws.markPeriod K := by
    exact_mod_cast LambertDigits.Digits.Laws.markPeriod_pos K
  have hs : (∑ a : ZMod (LambertDigits.Digits.Laws.markPeriod K),
      marksResiduesTest K R γ a * marksResiduesTest K R γ (a + (b : ZMod _))) ≤
        (LambertDigits.Digits.Laws.markPeriod K : ℝ) := by
    calc
      _ ≤ ∑ a : ZMod (LambertDigits.Digits.Laws.markPeriod K), (1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        exact mul_le_one₀ (marks_residues_test_le_one K R γ a)
          (marks_residues_test_nonneg K R γ _) (marks_residues_test_le_one K R γ _)
      _ = _ := by simp
  unfold marksAutocorrelationReal
  calc
    _ ≤ (LambertDigits.Digits.Laws.markPeriod K : ℝ)⁻¹ * LambertDigits.Digits.Laws.markPeriod K :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 1 := inv_mul_cancel₀ hq.ne'

theorem marks_autocorrelation_norm_le_one (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b : ℤ) : ‖marksAutocorrelation K R γ b‖ ≤ 1 := by
  rw [marksAutocorrelation, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (marks_autocorrelation_real_nonneg K R γ b)]
  exact marks_autocorrelation_real_le_one K R γ b

theorem marks_autocorrelation_periodic (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    Function.Periodic (marksAutocorrelation K R γ) (LambertDigits.Digits.Laws.markPeriod K : ℤ) := by
  intro b
  simp only [marksAutocorrelation, marksAutocorrelationReal, Int.cast_add,
    Int.cast_natCast, ZMod.natCast_self, add_zero]

theorem marks_autocorrelation_even (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℤ) :
    marksAutocorrelation K R γ (-b) = marksAutocorrelation K R γ b := by
  unfold marksAutocorrelation marksAutocorrelationReal
  rw [Int.cast_neg, periodic_autocorrelation_neg]

theorem marks_autocorrelation_mean (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) :
    periodicWeightMean (LambertDigits.Digits.Laws.markPeriod K) (marksAutocorrelation K R γ) =
      (periodicClassDensity K R γ : ℂ) ^ 2 := by
  have hm := periodic_autocorrelation_mean (marksResiduesTest K R γ)
    (LambertDigits.Digits.Laws.markPeriod K : ℝ)⁻¹
  rw [marks_residues_test_mean] at hm
  rw [sum_zmod_eq_sum_fin] at hm
  have hm' := congrArg (fun x : ℝ => (x : ℂ)) hm
  simpa only [periodicWeightMean, marksAutocorrelation,
    marksAutocorrelationReal, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow, Int.cast_natCast]
    using hm'

theorem marks_autocorrelation_nat_count (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℕ) :
    marksAutocorrelation K R γ (b : ℤ) =
      (((@Nat.count (fun n =>
          LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val ∧
          LambertDigits.Digits.Laws.periodicMark K (n + 1 + b) % 2 ^ R = γ.val.val)
        (fun n => Classical.propDecidable _) (LambertDigits.Digits.Laws.markPeriod K) : ℕ) : ℝ) /
          (LambertDigits.Digits.Laws.markPeriod K : ℝ) : ℂ) := by
  have hs : (∑ a : ZMod (LambertDigits.Digits.Laws.markPeriod K),
      marksResiduesTest K R γ a * marksResiduesTest K R γ (a + (b : ZMod _))) =
        (@Nat.count (fun n =>
          LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val ∧
          LambertDigits.Digits.Laws.periodicMark K (n + 1 + b) % 2 ^ R = γ.val.val)
          (fun n => Classical.propDecidable _) (LambertDigits.Digits.Laws.markPeriod K) : ℝ) := by
    rw [sum_zmod_eq_sum_fin]
    simp_rw [← Nat.cast_add, marks_residues_test_nat_cast]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
      (if LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val then (1 : ℝ) else 0) *
      (if LambertDigits.Digits.Laws.periodicMark K (n + b + 1) % 2 ^ R = γ.val.val then (1 : ℝ) else 0)),
      Nat.count_eq_card_filter_range, ← Finset.sum_boole]
    apply sum_congr rfl
    intro a ha
    have he : a + b + 1 = a + 1 + b := by omega
    rw [he]
    split_ifs <;> norm_num at * <;> tauto
  unfold marksAutocorrelation marksAutocorrelationReal
  simp only [Int.cast_natCast, hs, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

#print axioms marks_autocorrelation_mean
#print axioms marks_autocorrelation_nat_count

end LambertDigits.Collision
