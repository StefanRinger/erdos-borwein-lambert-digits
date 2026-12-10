import LambertDigits.Binary.TypeAggregation

/-! # Natural densities of arbitrary predicates of the actual two-site types -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Binary LambertDigits.Resonance.ZeroBlocks

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), elementary bounds for
the literal positive-prefix proportion of any predicate. -/
theorem predicateProportionBounds (P : ℕ → Prop) (N : ℕ) :
    0 ≤ predicateProportion P N ∧ predicateProportion P N ≤ 1 := by
  refine ⟨by unfold predicateProportion; positivity, ?_⟩
  by_cases hN : N = 0
  · simp [predicateProportion, hN]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hc : (((Ioc 0 N).filter P).card : ℝ) ≤ N := by
    exact_mod_cast (show ((Ioc 0 N).filter P).card ≤ N by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card (filter_subset P (Ioc 0 N)))
  exact (div_le_one hN0).mpr hc

/-- Paper: cor:single-gap (Corollary 4.7), translation preserves
the actual bad set inside a slightly longer positive prefix. -/
theorem shiftedBadTypeCountLe (P k N b : ℕ) :
    ((Ioc 0 N).filter (fun n => badType P k (n+b))).card ≤
      ((Ioc 0 (N+b)).filter (badType P k)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n+b)
  · intro n hn
    change n+b ∈ _
    obtain ⟨hnI, hbad⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hbad⟩
  · intro n hn m hm he
    change n+b=m+b at he
    omega

/-- Paper: cor:single-gap (Corollary 4.7), one common periodic
approximation controls arbitrary predicates of both sites without independence. -/
theorem pairTypeCappedError {a : ℕ} (d : GeneralLocalData a)
    (q b P k : ℕ) (A : LocalType × LocalType → Prop) {N : ℕ}
    (hN : 0 < N) (hb : b ≤ N) (hS : ∀ p ∈ d.S₀, p ≤ P) :
    |predicateProportion (fun n => A (sourceType d q n, sourceType d q (n+b))) N -
      predicateProportion (fun n => A (cappedSourceType d q P k n,
        cappedSourceType d q P k (n+b))) N| ≤ 3 * badTypeError P k := by
  have hcard := abs_filter_card_sub_le (Ioc 0 N)
    (fun n => A (sourceType d q n, sourceType d q (n+b)))
    (fun n => A (cappedSourceType d q P k n, cappedSourceType d q P k (n+b)))
    (fun n => badType P k n ∨ badType P k (n+b)) (by
      intro n hn hgood
      have hn0 := (mem_Ioc.mp hn).1
      have hgood' := not_or.mp hgood
      rw [sourceType_eq_cappedSourceType d hn0 hS hgood'.1,
        sourceType_eq_cappedSourceType d (show 0 < n+b by omega) hS hgood'.2])
  have hcover : ((Ioc 0 N).filter (fun n => badType P k n ∨ badType P k (n+b))).card ≤
      ((Ioc 0 N).filter (badType P k)).card +
      ((Ioc 0 N).filter (fun n => badType P k (n+b))).card := by
    rw [filter_or]
    exact card_union_le _ _
  have hcount :
      (((Ioc 0 N).filter (fun n => badType P k n ∨ badType P k (n+b))).card : ℝ) ≤
        3 * (N : ℝ) * badTypeError P k := by
    have hc :
        (((Ioc 0 N).filter (fun n => badType P k n ∨ badType P k (n+b))).card : ℝ) ≤
        (((Ioc 0 N).filter (badType P k)).card : ℝ) +
        (((Ioc 0 (N+b)).filter (badType P k)).card : ℝ) := by
      exact_mod_cast hcover.trans (Nat.add_le_add_left (shiftedBadTypeCountLe P k N b) _)
    have hzero := badType_prefix_count_le P k N
    have hshift := badType_prefix_count_le P k (N+b)
    have hbR : (b : ℝ) ≤ N := by exact_mod_cast hb
    rw [Nat.cast_add] at hshift
    nlinarith [badTypeError_nonneg P k,
      mul_le_mul_of_nonneg_right hbR (badTypeError_nonneg P k)]
  unfold predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hNabs]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (3*(N : ℝ)*badTypeError P k)/N :=
      div_le_div_of_nonneg_right (hcard.trans (by convert! hcount using 1 <;> congr 2 <;> ext n <;> simp)) hN0.le
    _ = _ := by field_simp

/-- Paper: cor:single-gap (Corollary 4.7), every arbitrary
predicate of the true pair of types has a natural density. The proof uses
one periodic approximation and the actual joint exception at the two sites. -/
theorem pairTypePredicateHasDensity {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (b : ℕ) (A : LocalType × LocalType → Prop) :
    ∃ κ : ℝ, Tendsto
      (predicateProportion (fun n => A (sourceType d q n, sourceType d q (n+b))))
      atTop (𝓝 κ) := by
  let f := predicateProportion (fun n => A (sourceType d q n, sourceType d q (n+b)))
  refine ⟨Filter.liminf f atTop, ?_⟩
  apply tendsto_liminf_of_approximate_limits f
    (fun P => predicateProportion (fun n => A
      (cappedSourceType d q P (2*P) n, cappedSourceType d q P (2*P) (n+b))))
    (fun P => predicateResidueDensity (fun n => A
      (cappedSourceType d q P (2*P) n, cappedSourceType d q P (2*P) (n+b)))
      (typeModulus q P (2*P)))
    (fun P => 3*badTypeError P (2*P))
    (isBoundedUnder_of ⟨0, fun N => (predicateProportionBounds _ N).1⟩)
    (isCoboundedUnder_ge_of_le atTop (fun N => (predicateProportionBounds _ N).2))
    (by simpa only [mul_zero] using badTypeError_diagonal_tendsto_zero.const_mul 3)
  · intro P
    apply predicateProportion_tendsto_of_periodic _ (typeModulus_pos hq P (2*P))
    intro n
    rw [cappedSourceType_periodic,
      show n+typeModulus q P (2*P)+b = (n+b)+typeModulus q P (2*P) by omega,
      cappedSourceType_periodic]
  · filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with P hP
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop b] with N hN hb
    exact pairTypeCappedError d q b P (2*P) A hN hb
      (fun p hp => (Finset.le_sup (f := id) hp).trans hP)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.pairTypeCappedError
#print axioms LambertDigits.Pairs.FixedGap.pairTypePredicateHasDensity
