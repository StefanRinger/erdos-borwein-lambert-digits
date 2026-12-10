import LambertDigits.Probability.Antipinning

/-! # The boundary value η=0

The logarithmic formula in Lemma is used for η>0. At η=0 every
actual hit is impossible; this trivial boundary case is established
separately here without a logarithmic convention.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
namespace ReadField
variable {S : Type*} [Fintype S] {J k : ℕ} (F : ReadField S J k)

/-- A list hitting a cell has no reference mass when its reference hit mass is zero. -/
theorem q_atom_zero_of_zero_reference (hq : F.smallReference 0)
    (s : S) (i : Fin k) (z : targetList J) (a : Fin J) (ha : a ∈ z) :
    F.q s i z = 0 := by
  have hle : F.q s i z ≤ F.referenceHits s i a := by
    rw [F.reference_hits_eq]
    calc
      F.q s i z = (if a ∈ z then F.q s i z else 0) := by simp only [ha, if_true]
      _ ≤ ∑ y, if a ∈ y then F.q s i y else 0 :=
        Finset.single_le_sum (f := fun y : targetList J => if a ∈ y then F.q s i y else 0)
          (fun y _ => by split_ifs; exact F.q_nonneg s i y; exact le_rfl) (mem_univ z)
  exact le_antisymm (hle.trans (hq s i a)) (F.q_nonneg s i z)

/-- The zero-prefix convention is also correct: all conditional hit rates are zero. -/
theorem p_zero_of_zero_reference (hq : F.smallReference 0)
    (s : S) (i : Fin k) (x : path J k) (a : Fin J) : F.p s i x a = 0 := by
  unfold p
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with ha
  · by_contra hw
    exact F.w_ll_q s i x z hw (F.q_atom_zero_of_zero_reference hq s i z a ha)
  · rfl

theorem lambda_zero_of_zero_reference (hq : F.smallReference 0)
    (s : S) (x : path J k) (a : Fin J) : F.Lambda s x a = 0 := by
  simp only [Lambda, F.p_zero_of_zero_reference hq, sum_const_zero]

/-- On the actual support, each site consists of the empty target list. -/
theorem list_empty_of_zero_reference (hq : F.smallReference 0)
    (s : S) (x : path J k) (hx : F.P s x ≠ 0) (i : Fin k) : x i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact F.P_ll_q s x hx i (F.q_atom_zero_of_zero_reference hq s i (x i) a ha)

/-- The actual count is identically zero on the P support. -/
theorem n_zero_of_zero_reference (hq : F.smallReference 0)
    (s : S) (x : path J k) (hx : F.P s x ≠ 0) (a : Fin J) : N x a = 0 := by
  simp [N, hits, F.list_empty_of_zero_reference hq s x hx]

theorem s2_at_zero_of_zero_reference (hq : F.smallReference 0) (s : S) : F.s2At s = 0 := by
  simp only [s2At, expectation, F.p_zero_of_zero_reference hq, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, mul_zero]

/-- Antipinning at η=0 needs neither geometry nor an entropy estimate. -/
theorem s2_zero_of_zero_reference (hq : F.smallReference 0) : F.S2 = 0 := by
  simp only [S2, F.s2_at_zero_of_zero_reference hq, mul_zero, sum_const_zero]

theorem b_zero_of_zero_reference (hq : F.smallReference 0) : F.b = 0 := by
  have hE (s : S) (a : Fin J) : expectation (F.P s) (fun x => N x a) = 0 := by
    unfold expectation
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : F.P s x = 0
    · simp only [hx, zero_mul]
    · simp only [F.n_zero_of_zero_reference hq s x hx a, mul_zero]
  simp only [b, hE, sum_const_zero, mul_zero, zero_div]

/-- For a positive cell count, the actual void fraction is exactly one. -/
theorem empty_one_of_zero_reference (hq : F.smallReference 0) (hJ : 0 < J) : F.empty = 1 := by
  have hE (s : S) (a : Fin J) :
      expectation (F.P s) (fun x => if N x a = 0 then 1 else 0) = 1 := by
    calc
      _ = expectation (F.P s) (fun _ => (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : F.P s x = 0
        · simp only [hx, zero_mul]
        · simp only [F.n_zero_of_zero_reference hq s x hx a, if_true]
      _ = 1 := expectation_constant (F.law s) 1
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hJ)
  simp only [empty, hE, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul, F.π_sum, one_mul, div_self hJne]

#print axioms p_zero_of_zero_reference
#print axioms n_zero_of_zero_reference
#print axioms s2_zero_of_zero_reference
#print axioms empty_one_of_zero_reference
end ReadField
end LambertDigits.Probability
