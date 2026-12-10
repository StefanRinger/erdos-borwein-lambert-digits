import LambertDigits.Binary.TypeDensityMoment

/-!
# Tightness and total mass of the actual type densities
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

theorem sourceTypeFrequency_sum {a : ℕ} (d : GeneralLocalData a)
    (q N : ℕ) (F : Finset LocalType) :
    (∑ T ∈ F, sourceTypeFrequency d q T N) =
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => sourceType d q n ∈ F) N := by
  classical
  have hh := sourceTypeFrequency_weighted_sum d q N F (fun _ => (1 : ℝ))
  simp only [mul_one] at hh
  rw [hh, ← sum_filter, sum_const]
  simp only [LambertDigits.Resonance.ZeroBlocks.predicateProportion, nsmul_eq_mul, mul_one]
  congr

theorem sourceTypeFrequency_sum_le_one {a : ℕ} (d : GeneralLocalData a)
    (q N : ℕ) (F : Finset LocalType) :
    (∑ T ∈ F, sourceTypeFrequency d q T N) ≤ 1 := by
  classical
  rw [sourceTypeFrequency_sum]
  have hh := LambertDigits.Resonance.ZeroBlocks.supportProportion_le_one
    (fun n => if sourceType d q n ∈ F then 1 else 0) N
  simp [LambertDigits.Resonance.ZeroBlocks.supportProportion] at hh
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  convert hh using 1 <;> congr

theorem typeDensity_sum_le_one {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (F : Finset LocalType) :
    (∑ T ∈ F, typeDensity d q T) ≤ 1 := by
  have hlim := tendsto_finsetSum (x := atTop) F
    (fun T hT => sourceTypeFrequency_tendsto d hq T)
  exact le_of_tendsto hlim
    (Eventually.of_forall (fun N => sourceTypeFrequency_sum_le_one d q N F))

theorem typeDensity_summable {a : ℕ} (d : GeneralLocalData a) {q : ℕ} (hq : 0 < q) :
    Summable (typeDensity d q) :=
  summable_of_sum_le (typeDensity_nonneg d q) (typeDensity_sum_le_one d hq)

theorem typeDensity_tsum_le_one {a : ℕ} (d : GeneralLocalData a) {q : ℕ} (hq : 0 < q) :
    (∑' T : LocalType, typeDensity d q T) ≤ 1 :=
  Real.tsum_le_of_sum_le (typeDensity_nonneg d q) (typeDensity_sum_le_one d hq)

/-- The finite image of the capped periodic type function. -/
def cappedSourceTypeRange {a : ℕ} (d : GeneralLocalData a) (q P k : ℕ) : Finset LocalType :=
  (range (typeModulus q P k)).image (cappedSourceType d q P k)

theorem cappedSourceType_mem_range {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (P k n : ℕ) :
    cappedSourceType d q P k n ∈ cappedSourceTypeRange d q P k := by
  apply mem_image.mpr
  refine ⟨n % typeModulus q P k,
    mem_range.mpr (Nat.mod_lt n (typeModulus_pos hq P k)), ?_⟩
  exact cappedSourceType_eq_of_modEq d (by simp [Nat.ModEq])

theorem typeDensity_cappedRange_lower {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (P k : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ P) :
    1 - badTypeError P k ≤
      ∑ T ∈ cappedSourceTypeRange d q P k, typeDensity d q T := by
  classical
  let F := cappedSourceTypeRange d q P k
  have hlim := tendsto_finsetSum (x := atTop) F
    (fun T hT => sourceTypeFrequency_tendsto d hq T)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => sourceType d q n ∈ F) (fun _ => True) (badType P k)
    (fun n hn hgood => by
      rw [sourceType_eq_cappedSourceType d (mem_Ioc.mp hn).1 hS hgood]
      exact iff_true_intro (cappedSourceType_mem_range d hq P k n))
  simp only [filter_true, Nat.card_Ioc, Nat.sub_zero] at hc
  have hc' : |(((Ioc 0 N).filter (fun n => sourceType d q n ∈ F)).card : ℝ) - (N : ℝ)| ≤
      (((Ioc 0 N).filter (badType P k)).card : ℝ) := by
    convert hc using 1 <;> congr
  have hl : (N : ℝ) - (((Ioc 0 N).filter (fun n => sourceType d q n ∈ F)).card : ℝ) ≤
      (((Ioc 0 N).filter (badType P k)).card : ℝ) := by
    have h := (abs_le.mp hc').1
    linarith
  have he := (div_le_div_of_nonneg_right hl hNr.le).trans (badType_prefix_mean_le P k N)
  rw [sub_div, div_self hNr.ne'] at he
  rw [sourceTypeFrequency_sum]
  have hres : 1 - badTypeError P k ≤
      (((Ioc 0 N).filter (fun n => sourceType d q n ∈ F)).card : ℝ) / N := by linarith
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  convert hres using 1 <;> congr

/-- No mass escapes through infinitely many type records. -/
theorem typeDensity_tsum_eq_one {a : ℕ} (d : GeneralLocalData a) {q : ℕ} (hq : 0 < q) :
    (∑' T : LocalType, typeDensity d q T) = 1 := by
  apply le_antisymm (typeDensity_tsum_le_one d hq)
  have hlim : Tendsto (fun P : ℕ => 1 - badTypeError P (2 * P)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub badTypeError_diagonal_tendsto_zero
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with P hP
  have hl := typeDensity_cappedRange_lower d hq P (2 * P)
    (fun p hp => (Finset.le_sup (f := id) hp).trans hP)
  exact hl.trans ((typeDensity_summable d hq).sum_le_tsum _
    (fun T hT => typeDensity_nonneg d q T))

theorem typeDensity_pos_exists_source {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) {T : LocalType} (hT : 0 < typeDensity d q T) :
    ∃ n : ℕ, 0 < n ∧ sourceType d q n = T := by
  classical
  obtain ⟨N, hN⟩ := ((sourceTypeFrequency_tendsto d hq T).eventually_const_lt hT).exists
  have hcard : ((Ioc 0 N).filter (fun n => sourceType d q n = T)).card ≠ 0 := by
    intro hz
    simp only [sourceTypeFrequency, hz, Nat.cast_zero, zero_div, lt_self_iff_false] at hN
  obtain ⟨n, hn⟩ := card_pos.mp (Nat.pos_of_ne_zero hcard)
  exact ⟨n, (mem_Ioc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩

theorem sourceType_support_prime {a : ℕ} (d : GeneralLocalData a) (q n : ℕ)
    {p : ℕ} (hp : p ∈ (sourceType d q n).1.support) : Nat.Prime p := by
  simp only [sourceType, Finsupp.support_filter, mem_filter] at hp
  exact Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp.1)

theorem typeDensity_pos_support_prime {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) {T : LocalType} (hT : 0 < typeDensity d q T)
    {p : ℕ} (hp : p ∈ T.1.support) : Nat.Prime p := by
  obtain ⟨n, hn, htype⟩ := typeDensity_pos_exists_source d hq hT
  apply sourceType_support_prime d q n
  simpa only [htype] using hp

theorem typeDensity_ne_zero_support_prime {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) {T : LocalType} (hT : typeDensity d q T ≠ 0)
    {p : ℕ} (hp : p ∈ T.1.support) : Nat.Prime p :=
  typeDensity_pos_support_prime d hq (lt_of_le_of_ne (typeDensity_nonneg d q T) hT.symm) hp

#print axioms typeDensity_tsum_eq_one

end LambertDigits.Binary
