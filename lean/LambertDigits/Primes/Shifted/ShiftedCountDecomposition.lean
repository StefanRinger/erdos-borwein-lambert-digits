import LambertDigits.Primes.Shifted.ShiftedPrimeFibres
import LambertDigits.Primes.Shifted.SmoothRankin

/-! # The finite smooth-part decomposition of the shifted-prime count -/

noncomputable section
open Finset Real ArithmeticFunction
open scoped Classical

namespace LambertDigits.Primes.Shifted

def smallSmoothPartSet (T B : ℕ) (k : ℝ) : Finset ℕ :=
  (Icc 1 B).filter fun b => b ∈ Nat.factoredNumbers T.primesLE ∧
    (cardFactors b : ℝ) ≤ k

def largeSmoothPartSet (T B M : ℕ) : Finset ℕ :=
  (Ioc B M).filter fun b => b ∈ Nat.factoredNumbers T.primesLE

theorem shiftedIndex_le {s : ℤ} {X p : ℕ} (hpX : p ≤ X)
    (hpos : 0 < (p : ℤ) + s) : shiftedIndex s p ≤ X + s.natAbs := by
  have he := shiftedIndex_cast hpos
  have hs : s ≤ (s.natAbs : ℤ) := Int.le_natAbs
  omega

/-- `lem:shifted-omega`: every counted prime is either small
or lies in exactly its original complete smooth-part fibre.
-/
theorem shiftedOmegaCount_le_fibres (s : ℤ) (X T B : ℕ) (k : ℝ) :
    shiftedOmegaCount s X k ≤ T +
      (∑ b ∈ smallSmoothPartSet T B k, (shiftedPrimeFibre s X T b).card) +
      ∑ b ∈ largeSmoothPartSet T B (X + s.natAbs), (shiftedPrimeFibre s X T b).card := by
  let F := (Icc 1 X).filter fun p : ℕ => p.Prime ∧ 0 < (p : ℤ) + s ∧
    (cardFactors (shiftedIndex s p) : ℝ) ≤ k
  let A := smallSmoothPartSet T B k
  let D := largeSmoothPartSet T B (X + s.natAbs)
  let f := shiftedPrimeFibre s X T
  have hsub : F ⊆ Icc 1 T ∪ ((A.biUnion f) ∪ (D.biUnion f)) := by
    intro p hp
    obtain ⟨hpX, hprime, hpos, hΩ⟩ := mem_filter.mp hp
    by_cases hpT : p ≤ T
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hpX).1, hpT⟩)
    · let b := smoothPart T (shiftedIndex s p)
      have hb : 0 < b := smoothPart_pos _ _
      have hbfact : b ∈ Nat.factoredNumbers T.primesLE := smoothPart_mem_factoredNumbers _ _
      have hbp : p ∈ f b :=
        mem_filter.mpr ⟨hpX, hprime, lt_of_not_ge hpT, hpos, rfl⟩
      have hbM : b ≤ X + s.natAbs :=
        (smoothPart_le T (shiftedIndex_pos hpos)).trans
          (shiftedIndex_le (mem_Icc.mp hpX).2 hpos)
      have hbΩ0 : (cardFactors b : ℝ) ≤ (cardFactors (shiftedIndex s p) : ℝ) :=
        by exact_mod_cast cardFactors_smoothPart_le T (shiftedIndex s p)
      have hbΩ : (cardFactors b : ℝ) ≤ k := hbΩ0.trans hΩ
      apply mem_union_right
      by_cases hbB : b ≤ B
      · apply mem_union_left
        exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, hbB⟩, hbfact, hbΩ⟩, hbp⟩
      · apply mem_union_right
        exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hbB, hbM⟩, hbfact⟩, hbp⟩
  have hc := (card_le_card hsub).trans (card_union_le (Icc 1 T) ((A.biUnion f) ∪ (D.biUnion f)))
  have hu := card_union_le (A.biUnion f) (D.biUnion f)
  have ha : (A.biUnion f).card ≤ ∑ b ∈ A, (f b).card := card_biUnion_le
  have hd : (D.biUnion f).card ≤ ∑ b ∈ D, (f b).card := card_biUnion_le
  have ht : (Icc 1 T).card = T := by simp
  change F.card ≤ _
  change F.card ≤ T + (∑ b ∈ A, (f b).card) + ∑ b ∈ D, (f b).card
  omega

theorem smallSmoothPartSet_card_le (T B : ℕ) (k : ℝ) :
    (smallSmoothPartSet T B k).card ≤ B := by
  simpa only [smallSmoothPartSet, Nat.card_Icc, Nat.add_sub_cancel] using
    card_le_card (filter_subset (fun b => b ∈ Nat.factoredNumbers T.primesLE ∧ (cardFactors b : ℝ) ≤ k) (Icc 1 B))

/-- The prime-factor cutoff is bounded by the generating weight for
every positive real parameter at most one. -/
theorem sieveWeight_rankin_le {w k : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    {b : ℕ} (hbΩ : (cardFactors b : ℝ) ≤ k) :
    sieveWeight b / (b : ℝ) ≤ w ^ (-k) * sieveReciprocal w b := by
  have hpow : w ^ k ≤ w ^ (cardFactors b : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hw0 hw1 hbΩ
  have hmark : 1 ≤ w ^ (-k) * w ^ cardFactors b := by
    calc
      (1 : ℝ) = w ^ (-k) * w ^ k := by rw [← Real.rpow_add hw0]; simp
      _ ≤ w ^ (-k) * w ^ (cardFactors b : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hw0.le _)
      _ = _ := by rw [Real.rpow_natCast]
  have hfactor : 0 ≤ sieveWeight b / (b : ℝ) := div_nonneg (sieveWeight_nonneg b) (Nat.cast_nonneg b)
  have hh := mul_le_mul_of_nonneg_right hmark hfactor
  simpa only [one_mul, sieveReciprocal, mul_div_assoc, mul_assoc] using hh

/-- The summed small-part modulus corrections have the precise
parameter-dependent logarithmic exponent, uniformly in the cutoff k. -/
theorem exists_smallSmoothPart_weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T B : ℕ, 2 ≤ T → ∀ w : ℝ, 0 < w → w ≤ 1 →
      ∀ k : ℝ,
        (∑ b ∈ smallSmoothPartSet T B k, sieveWeight b / (b : ℝ)) ≤
          C * w ^ (-k) * (Real.log (T : ℝ)) ^ w := by
  obtain ⟨C, hC, hbound⟩ := exists_smooth_sieveReciprocal_log_bound
  refine ⟨C, hC, ?_⟩
  intro T B hT w hw0 hw1 k
  calc
    _ ≤ ∑ b ∈ smallSmoothPartSet T B k, w ^ (-k) * sieveReciprocal w b := by
      apply sum_le_sum
      intro b hb
      exact sieveWeight_rankin_le hw0 hw1 (mem_filter.mp hb).2.2
    _ = w ^ (-k) * ∑ b ∈ smallSmoothPartSet T B k, sieveReciprocal w b := (mul_sum _ _ _).symm
    _ ≤ w ^ (-k) * (C * (Real.log (T : ℝ)) ^ w) :=
      mul_le_mul_of_nonneg_left
        (hbound T hT w hw0.le hw1 _ (fun b hb => (mem_filter.mp hb).2.1))
        (Real.rpow_nonneg hw0.le _)
    _ = _ := by ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.shiftedIndex_le
#print axioms LambertDigits.Primes.Shifted.shiftedOmegaCount_le_fibres
#print axioms LambertDigits.Primes.Shifted.smallSmoothPartSet_card_le
#print axioms LambertDigits.Primes.Shifted.sieveWeight_rankin_le
#print axioms LambertDigits.Primes.Shifted.exists_smallSmoothPart_weight_bound
