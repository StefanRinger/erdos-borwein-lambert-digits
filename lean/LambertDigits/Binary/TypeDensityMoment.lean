import LambertDigits.Binary.Foundations
import LambertDigits.Binary.Exceptions

/-! # Actual type densities and their arithmetic moment

The finite records use capped divisibility even on the zero residue.  They
therefore define periodic functions, unlike `Nat.factorization 0`.  Outside
the exceptional set already counted in `LambertDigits.Binary.Exceptions`, their records equal the
literal source types.  This proves existence of each natural type density.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

set_option backward.isDefEq.respectTransparency false

def typeHeight (T : LocalType) : ℕ := 1 + T.1.sum (fun _ v => v)

theorem typeHeight_sourceType {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeHeight (sourceType d q n) = dStar d.S₀ n :=
  (dStar_eq_filtered_sum d.S₀ n).symm

def cappedSourceValuations {a : ℕ} (d : GeneralLocalData a) (P k n : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset P.primesLE
    (fun p => if p ∈ P.primesLE then
      let v := LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n
      if p ∈ d.S₀ ∨ 2 ≤ v then v else 0
      else 0)
    (by intro p hp; by_contra hnot; simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hp)

def cappedSourceType {a : ℕ} (d : GeneralLocalData a) (q P k n : ℕ) : LocalType :=
  (cappedSourceValuations d P k n, n % q)

def typeModulus (q P k : ℕ) : ℕ := q * ∏ p ∈ P.primesLE, p ^ (k + 1)

theorem typeModulus_pos {q : ℕ} (hq : 0 < q) (P k : ℕ) :
    0 < typeModulus q P k := by
  apply Nat.mul_pos hq
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem prime_power_dvd_typeModulus {q P k p : ℕ} (hp : p ∈ P.primesLE) :
    p ^ (k + 1) ∣ typeModulus q P k :=
  (dvd_prod_of_mem (fun p => p ^ (k + 1)) hp).trans (dvd_mul_left _ _)

theorem cappedSourceType_eq_of_modEq {a q P k m n : ℕ} (d : GeneralLocalData a)
    (hmod : Nat.ModEq (typeModulus q P k) m n) :
    cappedSourceType d q P k m = cappedSourceType d q P k n := by
  apply Prod.ext
  · apply Finsupp.ext
    intro p
    simp only [cappedSourceType, cappedSourceValuations, Finsupp.onFinset_apply]
    by_cases hp : p ∈ P.primesLE
    · simp only [hp, ↓reduceIte]
      rw [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq (prime_power_dvd_typeModulus hp) hmod]
    · simp only [hp, ↓reduceIte]
  · exact hmod.of_dvd (dvd_mul_right _ _)

theorem cappedSourceType_periodic {a : ℕ} (d : GeneralLocalData a) (q P k n : ℕ) :
    cappedSourceType d q P k (n + typeModulus q P k) = cappedSourceType d q P k n :=
  cappedSourceType_eq_of_modEq d (by simp [Nat.ModEq])

/-- Agreement with the actual prime valuations off the explicit exceptions. -/
theorem sourceType_eq_cappedSourceType {a q P k n : ℕ} (d : GeneralLocalData a)
    (hn : 0 < n) (hS : ∀ p ∈ d.S₀, p ≤ P) (hgood : ¬badType P k n) :
    sourceType d q n = cappedSourceType d q P k n := by
  apply Prod.ext
  · apply Finsupp.ext
    intro p
    change (if p ∈ d.S₀ ∨ 2 ≤ n.factorization p then n.factorization p else 0) = _
    simp only [cappedSourceType, cappedSourceValuations, Finsupp.onFinset_apply]
    by_cases hp : p ∈ P.primesLE
    · have hv := LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_factorization
        (Nat.prime_of_mem_primesLE hp) hn.ne' (by omega : 0 < k + 1)
        (show ¬p ^ (k + 1) ∣ n from fun hdiv => hgood (Or.inr ⟨p, hp, hdiv⟩))
      simp only [hp, ↓reduceIte, hv]
    · simp only [hp, ↓reduceIte]
      by_cases hpp : Nat.Prime p
      · have hpP : P < p := by
          by_contra hle
          exact hp (Nat.mem_primesLE.mpr ⟨by omega, hpp⟩)
        have hpS : p ∉ d.S₀ := fun hmem => (not_le_of_gt hpP) (hS p hmem)
        have hv : ¬2 ≤ n.factorization p := by
          intro hval
          exact hgood (Or.inl ⟨p, hpp, hpP,
            (hpp.pow_dvd_iff_le_factorization hn.ne').mpr hval⟩)
        simp only [hpS, hv, or_self, ↓reduceIte]
      · have hv : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime n hpp
        simp only [hv, Nat.reduceLeDiff, or_false]
        split_ifs <;> rfl
  · rfl

theorem sourceTypeFrequency_nonneg {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (T : LocalType) (N : ℕ) : 0 ≤ sourceTypeFrequency d q T N := by
  unfold sourceTypeFrequency
  positivity

theorem sourceTypeFrequency_le_one {a : ℕ} (d : GeneralLocalData a)
    (q : ℕ) (T : LocalType) (N : ℕ) : sourceTypeFrequency d q T N ≤ 1 := by
  by_cases hN : N = 0
  · simp [sourceTypeFrequency, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_one hNr).mpr
  have hc : ((Ioc 0 N).filter (fun n => sourceType d q n = T)).card ≤ N := by
    simpa using card_filter_le (Ioc 0 N) (fun n => sourceType d q n = T)
  exact_mod_cast hc

theorem typeDensity_nonneg {a : ℕ} (d : GeneralLocalData a) (q : ℕ) (T : LocalType) :
    0 ≤ typeDensity d q T := by
  apply le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop (sourceTypeFrequency_le_one d q T))
  exact Eventually.of_forall (sourceTypeFrequency_nonneg d q T)

theorem typeDensity_le_one {a : ℕ} (d : GeneralLocalData a) (q : ℕ) (T : LocalType) :
    typeDensity d q T ≤ 1 := by
  exact liminf_le_of_frequently_le
    (Eventually.of_forall (sourceTypeFrequency_le_one d q T)).frequently
    (isBoundedUnder_of ⟨0, sourceTypeFrequency_nonneg d q T⟩)

theorem sourceTypeFrequency_capped_error {a : ℕ} (d : GeneralLocalData a)
    (q P k : ℕ) (T : LocalType) (N : ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ P) :
    |sourceTypeFrequency d q T N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n => cappedSourceType d q P k n = T) N| ≤
      badTypeError P k := by
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => sourceType d q n = T) (fun n => cappedSourceType d q P k n = T)
    (badType P k) (fun n hn hgood => by
      rw [sourceType_eq_cappedSourceType d (mem_Ioc.mp hn).1 hS hgood])
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  unfold sourceTypeFrequency LambertDigits.Resonance.ZeroBlocks.predicateProportion
  rw [← sub_div, abs_div, hNabs]
  convert (div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    (badType_prefix_mean_le P k N) using 1 <;> congr

/-- Genuine natural frequencies of the countable literal type records. -/
theorem sourceTypeFrequency_tendsto {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (T : LocalType) :
    Tendsto (sourceTypeFrequency d q T) atTop (𝓝 (typeDensity d q T)) := by
  apply LambertDigits.Resonance.ZeroBlocks.tendsto_liminf_of_approximate_limits
    (sourceTypeFrequency d q T)
    (fun P => LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => cappedSourceType d q P (2 * P) n = T))
    (fun P => LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
      (fun n => cappedSourceType d q P (2 * P) n = T) (typeModulus q P (2 * P)))
    (fun P => badTypeError P (2 * P))
    (isBoundedUnder_of ⟨0, sourceTypeFrequency_nonneg d q T⟩)
    (isCoboundedUnder_ge_of_le atTop (sourceTypeFrequency_le_one d q T))
    badTypeError_diagonal_tendsto_zero
  · intro P
    exact LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic _
      (typeModulus_pos hq P (2 * P))
      (fun n => by rw [cappedSourceType_periodic])
  · filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with P hP
    exact Eventually.of_forall (fun N => sourceTypeFrequency_capped_error d q P (2 * P) T N
      (fun p hp => (Finset.le_sup (f := id) hp).trans hP))

/-- A finite weighted sum of type frequencies is the corresponding empirical
arithmetic average. -/
theorem sourceTypeFrequency_weighted_sum {a : ℕ} (d : GeneralLocalData a)
    (q N : ℕ) (F : Finset LocalType) (w : LocalType → ℝ) :
    (∑ T ∈ F, sourceTypeFrequency d q T N * w T) =
      (∑ n ∈ Ioc 0 N, if sourceType d q n ∈ F then w (sourceType d q n) else 0) / N := by
  have hterm (T : LocalType) : sourceTypeFrequency d q T N * w T =
      (∑ n ∈ Ioc 0 N, if sourceType d q n = T then w T else 0) / N := by
    rw [← sum_filter]
    simp only [sourceTypeFrequency, sum_const, nsmul_eq_mul]
    ring
  simp_rw [hterm]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  exact sum_ite_eq F (sourceType d q n) w

theorem sourceTypeFrequency_height_sq_sum_le {a : ℕ} (d : GeneralLocalData a)
    (q N : ℕ) (F : Finset LocalType) :
    (∑ T ∈ F, sourceTypeFrequency d q T N * (typeHeight T : ℝ) ^ 2) ≤
      dStarMomentConstant d.S₀ := by
  rw [sourceTypeFrequency_weighted_sum]
  apply le_trans _ (dStar_sq_prefix_mean_le d.S₀ N)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply sum_le_sum
  intro n hn
  split_ifs
  · rw [typeHeight_sourceType]
  · exact sq_nonneg _

/-- The quadratic moment of every finite family of actual type densities. -/
theorem typeDensity_height_sq_sum_le {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (F : Finset LocalType) :
    (∑ T ∈ F, typeDensity d q T * (typeHeight T : ℝ) ^ 2) ≤
      dStarMomentConstant d.S₀ := by
  have hlim := tendsto_finsetSum (x := atTop) F
    (fun T hT => (sourceTypeFrequency_tendsto d hq T).mul_const ((typeHeight T : ℝ) ^ 2))
  exact le_of_tendsto hlim (Eventually.of_forall (fun N =>
    sourceTypeFrequency_height_sq_sum_le d q N F))

theorem typeDensity_height_sq_summable {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) :
    Summable (fun T : LocalType => typeDensity d q T * (typeHeight T : ℝ) ^ 2) :=
  summable_of_sum_le
    (fun T => mul_nonneg (typeDensity_nonneg d q T) (sq_nonneg _))
    (typeDensity_height_sq_sum_le d hq)

theorem typeDensity_height_sq_tsum_le {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) :
    (∑' T : LocalType, typeDensity d q T * (typeHeight T : ℝ) ^ 2) ≤
      dStarMomentConstant d.S₀ :=
  Real.tsum_le_of_sum_le
    (fun T => mul_nonneg (typeDensity_nonneg d q T) (sq_nonneg _))
    (typeDensity_height_sq_sum_le d hq)

#print axioms sourceTypeFrequency_tendsto
#print axioms typeDensity_height_sq_tsum_le

end LambertDigits.Binary
