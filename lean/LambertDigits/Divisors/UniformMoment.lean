import LambertDigits.Divisors.Definitions

/-! # The literal supremum in the large-divisor moment condition

The supremum is taken over all real scales at least one, as in the
paper. Its finiteness is explicit, so that the total real-valued
supremum operation cannot conceal an unbounded family.
-/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Divisors

/-- `eq:pisot-large-moment`: the real-scale means whose supremum
defines the whole-tail moment.
-/
def realMomentMeans (c : ℕ → ℤ) (α : ℝ) (R : ℕ) : Set ℝ :=
  Set.range (fun X : {X : ℝ // 1 ≤ X} =>
    (∑ n ∈ Icc 1 ⌊X.val⌋₊, (positiveDivisorTail c R n) ^ α) / X.val)

/-- `eq:pisot-large-moment`: the literal real-scale supremum.
-/
def uniformTailMoment (c : ℕ → ℤ) (α : ℝ) (R : ℕ) : ℝ :=
  sSup (realMomentMeans c α R)

/-- `eq:pisot-large-moment`: the printed condition, with the
finiteness of each supremum made explicit.
-/
def HasUniformTailMoment (c : ℕ → ℤ) (α : ℝ) : Prop :=
  (∀ R, BddAbove (realMomentMeans c α R)) ∧
    Tendsto (uniformTailMoment c α) atTop (𝓝 0)

/-- `eq:pisot-large-moment`: the family contains the scale one.
-/
theorem realMomentMeans_nonempty (c : ℕ → ℤ) (α : ℝ) (R : ℕ) :
    (realMomentMeans c α R).Nonempty := by
  exact ⟨_, ⟨⟨1, le_rfl⟩, rfl⟩⟩

/-- `eq:pisot-large-moment`: every real-scale mean is nonnegative.
-/
theorem realMomentMeans_nonneg (c : ℕ → ℤ) (α : ℝ) (R : ℕ)
    {x : ℝ} (hx : x ∈ realMomentMeans c α R) : 0 ≤ x := by
  obtain ⟨X, rfl⟩ := hx
  exact div_nonneg
    (sum_nonneg fun n hn => Real.rpow_nonneg (positiveDivisorTail_nonneg c R n) α)
    (le_trans zero_le_one X.property)

/-- `eq:pisot-large-moment`: a finite supremum is nonnegative.
-/
theorem uniformTailMoment_nonneg (c : ℕ → ℤ) (α : ℝ) (R : ℕ)
    (hb : BddAbove (realMomentMeans c α R)) :
    0 ≤ uniformTailMoment c α R := by
  obtain ⟨x, hx⟩ := realMomentMeans_nonempty c α R
  exact (realMomentMeans_nonneg c α R hx).trans (le_csSup hb hx)

/-- `eq:pisot-large-moment`: the literal supremum condition is
equivalent to a vanishing uniform upper control, with the same exponent.
-/
theorem hasUniformTailMoment_iff (c : ℕ → ℤ) (α : ℝ) :
    HasUniformTailMoment c α ↔ HasLargeDivisorMoment c α := by
  rw [← hasLargeDivisorMoment_real_iff]
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨uniformTailMoment c α, ht, ?_⟩
    intro R X hX
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hX)).mp
    exact le_csSup (hb R) ⟨⟨X, hX⟩, rfl⟩
  · rintro ⟨t, ht, hmean⟩
    have hb (R : ℕ) : BddAbove (realMomentMeans c α R) := by
      refine ⟨t R, ?_⟩
      rintro x ⟨X, rfl⟩
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one X.property)).mpr
        (hmean R X.val X.property)
    refine ⟨hb, ?_⟩
    apply squeeze_zero' (Eventually.of_forall fun R =>
      uniformTailMoment_nonneg c α R (hb R)) ?_ ht
    apply Eventually.of_forall
    intro R
    apply csSup_le (realMomentMeans_nonempty c α R)
    rintro x ⟨X, rfl⟩
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one X.property)).mpr
      (hmean R X.val X.property)

end LambertDigits.Divisors

#print axioms LambertDigits.Divisors.realMomentMeans_nonempty
#print axioms LambertDigits.Divisors.realMomentMeans_nonneg
#print axioms LambertDigits.Divisors.uniformTailMoment_nonneg
#print axioms LambertDigits.Divisors.hasUniformTailMoment_iff
