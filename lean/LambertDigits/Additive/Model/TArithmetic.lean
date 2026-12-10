import LambertDigits.Additive.Model.TDefinitions
import LambertDigits.Additive.Model.Arithmetic

/-!
# Arithmetic properties of the source set T

On squarefree numbers, every function in the class equals omega. On four
times an odd squarefree number, it differs by the fixed integer shift
w(4)-1. The resulting fiber estimate also retains the possible shift -1.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

theorem T_pos {n : ℕ} (hn : T n) : 0 < n := by
  rcases hn with hs | ⟨r, _, hs, rfl⟩
  · exact Nat.pos_of_ne_zero hs.ne_zero
  · exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hs.ne_zero)

theorem not_squarefree_four_mul (r : ℕ) : ¬ Squarefree (4 * r) := by
  intro hs
  have hnot := (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two
  exact hnot ⟨r, by ring⟩

theorem T_parts_disjoint {n : ℕ} (hn : Squarefree n) :
    ¬ ∃ r : ℕ, Odd r ∧ Squarefree r ∧ n = 4 * r := by
  rintro ⟨r, _, _, rfl⟩
  exact not_squarefree_four_mul r hn

/-- On all positive squarefree numbers, w and omega agree. -/
theorem w_eq_omega_of_squarefree {w : ℕ → ℕ} (hw : Class w)
    {n : ℕ} (hn : Squarefree n) : w n = LambertDigits.Arithmetic.Model.omega n := by
  rw [additive.eq_sum_primePowers hw.additive hn.ne_zero,
    additive.eq_sum_primePowers omega_class.additive hn.ne_zero]
  apply sum_congr rfl
  intro p hpn
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hv := Nat.factorization_eq_one_of_squarefree hn hp
    (Nat.dvd_of_mem_primeFactors hpn)
  rw [hv, pow_one, hw.prime p hp, omega_class.prime p hp]

theorem coprime_four_of_odd {r : ℕ} (hr : Odd r) : Nat.Coprime 4 r := by
  simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using
    (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hr))

theorem omega_four : LambertDigits.Arithmetic.Model.omega 4 = 1 := by
  simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num, LambertDigits.Arithmetic.Model.omega] using
    (ArithmeticFunction.cardDistinctFactors_apply_prime_pow
      Nat.prime_two (by decide : (2 : ℕ) ≠ 0))

/-- Intermediate natural-number form, without truncated subtraction. -/
theorem w_four_mul_add_one {w : ℕ → ℕ} (hw : Class w)
    {r : ℕ} (hr : Odd r) (hs : Squarefree r) :
    w (4 * r) + 1 = LambertDigits.Arithmetic.Model.omega (4 * r) + w 4 := by
  have hc := coprime_four_of_odd hr
  rw [hw.additive (by decide : (4 : ℕ) ≠ 0) hs.ne_zero hc,
    omega_class.additive (by decide : (4 : ℕ) ≠ 0) hs.ne_zero hc,
    w_eq_omega_of_squarefree hw hs, omega_four]
  omega

theorem four_shift_ge_neg_one (w : ℕ → ℕ) : -1 ≤ fourShift w := by
  unfold fourShift
  omega

/-- The literal integer shift formula on the second part of T. -/
theorem w_four_mul_int {w : ℕ → ℕ} (hw : Class w)
    {r : ℕ} (hr : Odd r) (hs : Squarefree r) :
    (w (4 * r) : ℤ) = (LambertDigits.Arithmetic.Model.omega (4 * r) : ℤ) + fourShift w := by
  have h : (w (4 * r) : ℤ) + 1 = (LambertDigits.Arithmetic.Model.omega (4 * r) : ℤ) + (w 4 : ℤ) := by
    exact_mod_cast w_four_mul_add_one hw hr hs
  unfold fourShift
  omega

@[simp] theorem HplusZ_natCast (m : ℕ) : HplusZ (m : ℤ) = LambertDigits.Arithmetic.Model.Hplus m := by
  simp [HplusZ]

theorem HplusZ_eq_zero_of_nonpos {z : ℤ} (hz : z ≤ 0) : HplusZ z = 0 := by
  simp [HplusZ, Int.toNat_of_nonpos hz, LambertDigits.Arithmetic.Model.Hplus]

theorem HT_le_H (w : ℕ → ℕ) (m : ℕ) : HT w m ≤ H w m := by
  apply card_le_card
  intro n hn
  obtain ⟨hn, _, heq⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn, heq⟩

/-- Pointwise domination in natural-number notation. The second
summand is automatically zero at negative integer target heights. -/
theorem HT_le_Hplus_add_shift {w : ℕ → ℕ} (hw : Class w) (m : ℕ) :
    HT w m ≤ LambertDigits.Arithmetic.Model.Hplus m + LambertDigits.Arithmetic.Model.Hplus (m + 1 - w 4) := by
  let A := (Icc 1 m).filter
    (fun n => Squarefree n ∧ shift w n = m)
  let B := (Icc 1 m).filter
    (fun n => (∃ r : ℕ, Odd r ∧ Squarefree r ∧ n = 4 * r) ∧
      shift w n = m)
  have hsub : (Icc 1 m).filter (fun n => T n ∧ shift w n = m) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hn, hT, heq⟩ := mem_filter.mp hn
    rcases hT with hs | hr
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hn, hs, heq⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hn, hr, heq⟩))
  have hA : A.card ≤ LambertDigits.Arithmetic.Model.Hplus m := by
    apply card_le_card
    intro n hn
    obtain ⟨hn, hs, heq⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn, ?_⟩
    simpa only [shift, LambertDigits.Arithmetic.Model.hPlus, w_eq_omega_of_squarefree hw hs] using heq
  have hB : B.card ≤ LambertDigits.Arithmetic.Model.Hplus (m + 1 - w 4) := by
    apply card_le_card
    intro n hn
    obtain ⟨hn, ⟨r, hr, hs, hnr⟩, heq⟩ := mem_filter.mp hn
    have hval : w n + 1 = LambertDigits.Arithmetic.Model.omega n + w 4 := by
      rw [hnr]
      exact w_four_mul_add_one hw hr hs
    have hheight : LambertDigits.Arithmetic.Model.hPlus n = m + 1 - w 4 := by
      unfold shift at heq
      unfold LambertDigits.Arithmetic.Model.hPlus
      omega
    have hle : n ≤ m + 1 - w 4 := by
      rw [← hheight]
      exact LambertDigits.Arithmetic.Model.source_le_height n
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hn).1, hle⟩, hheight⟩
  calc
    HT w m ≤ (A ∪ B).card := card_le_card hsub
    _ ≤ A.card + B.card := card_union_le A B
    _ ≤ LambertDigits.Arithmetic.Model.Hplus m + LambertDigits.Arithmetic.Model.Hplus (m + 1 - w 4) := Nat.add_le_add hA hB

theorem sub_four_shift_to_nat (w : ℕ → ℕ) (m : ℕ) :
    ((m : ℤ) - fourShift w).toNat = m + 1 - w 4 := by
  have h : (m : ℤ) - fourShift w = ((m + 1 : ℕ) : ℤ) - (w 4 : ℤ) := by
    simp only [fourShift, Nat.cast_add, Nat.cast_one]
    ring
  rw [h, Int.toNat_sub]

/-- H_T(m) <= H_+(m)+H_+(m-a), with zero extension for m-a<=0. -/
theorem HT_le_Hplus_add_HplusZ {w : ℕ → ℕ} (hw : Class w) (m : ℕ) :
    HT w m ≤ LambertDigits.Arithmetic.Model.Hplus m + HplusZ ((m : ℤ) - fourShift w) := by
  simpa only [HplusZ, sub_four_shift_to_nat] using HT_le_Hplus_add_shift hw m

theorem T_value_le {w : ℕ → ℕ} (hw : Class w) {n : ℕ} (hn : T n) :
    w n ≤ LambertDigits.Arithmetic.Model.omega n + w 4 := by
  rcases hn with hs | ⟨r, hr, hs, rfl⟩
  · rw [w_eq_omega_of_squarefree hw hs]
    exact Nat.le_add_right _ _
  · have h := w_four_mul_add_one hw hr hs
    omega

/-- The logarithmic shift on T, for the boundary loss in the first moment. -/
theorem T_growth {w : ℕ → ℕ} (hw : Class w) {n : ℕ} (hn : T n) :
    w n ≤ Nat.log 2 n + w 4 :=
  (T_value_le hw hn).trans (Nat.add_le_add_right
    (LambertDigits.Arithmetic.Model.omega_le_natLog (Nat.ne_of_gt (T_pos hn))) (w 4))

#print axioms w_eq_omega_of_squarefree
#print axioms w_four_mul_int
#print axioms HT_le_Hplus_add_shift
#print axioms HT_le_Hplus_add_HplusZ
#print axioms T_growth

end LambertDigits.Additive.Model
