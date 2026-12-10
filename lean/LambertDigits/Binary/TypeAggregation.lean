import LambertDigits.Binary.TypeMass

/-!
# Aggregation of the actual countable type partition

Every predicate of a type has a natural frequency equal to the sum of its
type densities. In particular an arbitrary map of the type records has the
pushforward density prescribed by the paper.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

def typePredicateProportion {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (A : LocalType → Prop) (N : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => A (sourceType d q n)) N

def typePredicateDensity {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (A : LocalType → Prop) : ℝ :=
  Filter.liminf (typePredicateProportion d q A) atTop

theorem typePredicateProportion_nonneg {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (A : LocalType → Prop) (N : ℕ) : 0 ≤ typePredicateProportion d q A N := by
  unfold typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  positivity

theorem typePredicateProportion_le_one {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (A : LocalType → Prop) (N : ℕ) : typePredicateProportion d q A N ≤ 1 := by
  classical
  have hh := LambertDigits.Resonance.ZeroBlocks.supportProportion_le_one
    (fun n => if A (sourceType d q n) then 1 else 0) N
  simp [LambertDigits.Resonance.ZeroBlocks.supportProportion] at hh
  unfold typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  convert hh using 1 <;> congr

theorem typePredicateProportion_capped_error {a : ℕ} (d : GeneralLocalData a)
    (q P k : ℕ) (A : LocalType → Prop) (N : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ P) :
    |typePredicateProportion d q A N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => A (cappedSourceType d q P k n)) N| ≤
      badTypeError P k := by
  classical
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => A (sourceType d q n)) (fun n => A (cappedSourceType d q P k n))
    (badType P k) (fun n hn hgood => by
      rw [sourceType_eq_cappedSourceType d (mem_Ioc.mp hn).1 hS hgood])
  unfold typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hNabs]
  convert (div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    (badType_prefix_mean_le P k N) using 1 <;> congr

theorem typePredicateProportion_tendsto {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (A : LocalType → Prop) :
    Tendsto (typePredicateProportion d q A) atTop (𝓝 (typePredicateDensity d q A)) := by
  apply LambertDigits.Resonance.ZeroBlocks.tendsto_liminf_of_approximate_limits
    (typePredicateProportion d q A)
    (fun P => LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => A (cappedSourceType d q P (2 * P) n)))
    (fun P => LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
      (fun n => A (cappedSourceType d q P (2 * P) n)) (typeModulus q P (2 * P)))
    (fun P => badTypeError P (2 * P))
    (isBoundedUnder_of ⟨0, typePredicateProportion_nonneg d q A⟩)
    (isCoboundedUnder_ge_of_le atTop (typePredicateProportion_le_one d q A))
    badTypeError_diagonal_tendsto_zero
  · intro P
    exact LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic _
      (typeModulus_pos hq P (2 * P))
      (fun n => by rw [cappedSourceType_periodic])
  · filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with P hP
    exact Eventually.of_forall (fun N => typePredicateProportion_capped_error d q P (2 * P) A N
      (fun p hp => (Finset.le_sup (f := id) hp).trans hP))

theorem sourceTypeFrequency_sum_filter_le_predicate {a : ℕ} (d : GeneralLocalData a)
    (q N : ℕ) (F : Finset LocalType) (A : LocalType → Prop) :
    (∑ T ∈ F.filter A, sourceTypeFrequency d q T N) ≤ typePredicateProportion d q A N := by
  classical
  rw [sourceTypeFrequency_sum]
  unfold typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub : (Ioc 0 N).filter (fun n => sourceType d q n ∈ F.filter A) ⊆
      (Ioc 0 N).filter (fun n => A (sourceType d q n)) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp (mem_filter.mp hn).2).2⟩
  have hcard : (((Ioc 0 N).filter (fun n => sourceType d q n ∈ F.filter A)).card : ℝ) ≤
      (((Ioc 0 N).filter (fun n => A (sourceType d q n))).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  convert hcard using 1 <;> congr

theorem typeDensity_sum_filter_le_predicateDensity {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (F : Finset LocalType) (A : LocalType → Prop) :
    (∑ T ∈ F.filter A, typeDensity d q T) ≤ typePredicateDensity d q A := by
  have hlim := tendsto_finsetSum (x := atTop) (F.filter A)
    (fun T hT => sourceTypeFrequency_tendsto d hq T)
  exact le_of_tendsto_of_tendsto hlim (typePredicateProportion_tendsto d hq A)
    (Eventually.of_forall (fun N => sourceTypeFrequency_sum_filter_le_predicate d q N F A))

theorem typeDensity_predicate_summable {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (A : LocalType → Prop) :
    Summable (fun T : LocalType => if A T then typeDensity d q T else 0) := by
  apply Summable.of_nonneg_of_le (f := typeDensity d q)
  · intro T
    split_ifs
    · exact typeDensity_nonneg d q T
    · exact le_rfl
  · intro T
    split_ifs
    · exact le_rfl
    · exact typeDensity_nonneg d q T
  · exact typeDensity_summable d hq

theorem typeDensity_tsum_predicate_le {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (A : LocalType → Prop) :
    (∑' T : LocalType, if A T then typeDensity d q T else 0) ≤ typePredicateDensity d q A := by
  apply Real.tsum_le_of_sum_le
  · intro T
    change 0 ≤ (if A T then typeDensity d q T else 0)
    split_ifs
    · exact typeDensity_nonneg d q T
    · exact le_rfl
  · intro F
    rw [← sum_filter]
    exact typeDensity_sum_filter_le_predicateDensity d hq F A

theorem typePredicateProportion_add_not {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (A : LocalType → Prop) {N : ℕ} (hN : 0 < N) :
    typePredicateProportion d q A N + typePredicateProportion d q (fun T => ¬A T) N = 1 := by
  classical
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc := card_filter_add_card_filter_not (s := Ioc 0 N) (fun n => A (sourceType d q n))
  simp only [Nat.card_Ioc, Nat.sub_zero] at hc
  have hcr : (((Ioc 0 N).filter (fun n => A (sourceType d q n))).card : ℝ) +
      (((Ioc 0 N).filter (fun n => ¬A (sourceType d q n))).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hc
  unfold typePredicateProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  rw [← add_div]
  convert div_self hNr using 1
  congr 1
  convert hcr using 1 <;> congr

theorem typePredicateDensity_add_not {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (A : LocalType → Prop) :
    typePredicateDensity d q A + typePredicateDensity d q (fun T => ¬A T) = 1 := by
  have hlim := (typePredicateProportion_tendsto d hq A).add
    (typePredicateProportion_tendsto d hq (fun T => ¬A T))
  have heq : (fun N => typePredicateProportion d q A N +
      typePredicateProportion d q (fun T => ¬A T) N) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact typePredicateProportion_add_not d q A hN
  have hlim' := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr' heq.symm
  exact tendsto_nhds_unique hlim hlim'

/-- Every union of literal types has the sum of their actual densities. -/
theorem typePredicateDensity_eq_tsum {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (A : LocalType → Prop) :
    typePredicateDensity d q A = ∑' T : LocalType, if A T then typeDensity d q T else 0 := by
  classical
  have hA := typeDensity_tsum_predicate_le d hq A
  have hNot := typeDensity_tsum_predicate_le d hq (fun T => ¬A T)
  have hsplit : (∑' T : LocalType, if A T then typeDensity d q T else 0) +
      (∑' T : LocalType, if ¬A T then typeDensity d q T else 0) = 1 := by
    have hadd := (typeDensity_predicate_summable d hq A).tsum_add
      (typeDensity_predicate_summable d hq (fun T => ¬A T))
    calc
      _ = ∑' T : LocalType, ((if A T then typeDensity d q T else 0) +
          (if ¬A T then typeDensity d q T else 0)) := by
        convert hadd.symm using 1 <;> congr
        all_goals
          funext T
          by_cases hT : A T <;> simp [hT]
      _ = ∑' T : LocalType, typeDensity d q T := by
        apply tsum_congr
        intro T
        by_cases hT : A T <;> simp [hT]
      _ = 1 := typeDensity_tsum_eq_one d hq
  have hpred := typePredicateDensity_add_not d hq A
  have hA' : (∑' T : LocalType, if A T then typeDensity d q T else 0) ≤
      typePredicateDensity d q A := by convert hA using 1 <;> congr
  have hNot' : (∑' T : LocalType, if ¬A T then typeDensity d q T else 0) ≤
      typePredicateDensity d q (fun T => ¬A T) := by
    convert hNot using 1 <;> congr
    funext T
    by_cases hT : A T <;> simp [hT]
  apply le_antisymm _ hA'
  linarith

theorem tendsto_typePredicateProportion_tsum {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (A : LocalType → Prop) :
    Tendsto (typePredicateProportion d q A) atTop
      (𝓝 (∑' T : LocalType, if A T then typeDensity d q T else 0)) := by
  rw [← typePredicateDensity_eq_tsum d hq A]
  exact typePredicateProportion_tendsto d hq A

/-- Natural frequencies after any aggregation of the countable type data.
No finiteness or countability condition on the target is needed for one fiber. -/
theorem tendsto_sourceType_aggregation {a : ℕ} {α : Type*} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (F : LocalType → α) (v : α) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => F (sourceType d q n) = v)) atTop
      (𝓝 (∑' T : LocalType, if F T = v then typeDensity d q T else 0)) :=
  tendsto_typePredicateProportion_tsum d hq (fun T => F T = v)

#print axioms typePredicateDensity_eq_tsum
#print axioms tendsto_sourceType_aggregation

end LambertDigits.Binary
