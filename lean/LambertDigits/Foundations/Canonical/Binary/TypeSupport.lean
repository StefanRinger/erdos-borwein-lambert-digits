import LambertDigits.Binary.TypeMass
import LambertDigits.Binary.ProxyIdentity
import LambertDigits.Binary.Growth
import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityFormula

/-!
# A positive-density type with a nonzero jump weight

The existing positive support-density theorem applies to the absolute local
data. Finite type tightness then prevents all nonzero-weight types from having
zero density. This is the arithmetic input needed for atomlessness.
-/

noncomputable section

open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Binary

theorem typeWeight_source_ne_zero_iff {a : ℕ} (d : GeneralLocalData a) (q n : ℕ) :
    typeWeight d (sourceType d q n) ≠ 0 ↔ d.coeff n ≠ 0 := by
  have ha : (a : ℚ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_a; omega : a ≠ 0)
  rw [typeWeight_source_eq_coeff_div]
  simp only [ne_eq, div_eq_zero_iff, pow_eq_zero_iff', ha, false_and, or_false,
    Int.cast_eq_zero]

theorem GeneralLocalData.supportProportion_absStar {a : ℕ} (d : GeneralLocalData a) (N : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.supportProportion d.absStar.coeff N =
      LambertDigits.Resonance.ZeroBlocks.supportProportion d.coeff N := by
  simp only [LambertDigits.Resonance.ZeroBlocks.supportProportion, GeneralLocalData.absStar_coeff,
    ne_eq, abs_eq_zero]

theorem GeneralLocalData.supportProportion_tendsto_positive {a : ℕ} (d : GeneralLocalData a) :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (LambertDigits.Resonance.ZeroBlocks.supportProportion d.coeff) atTop (𝓝 δ) := by
  have hstar : LambertDigits.Resonance.ZeroBlocks.IsMStar a d.absStar.coeff := ⟨d.absStar, fun n hn => rfl⟩
  refine ⟨LambertDigits.Resonance.ZeroBlocks.supportDensity d.absStar.coeff, LambertDigits.Resonance.ZeroBlocks.supportDensity_pos hstar, ?_⟩
  have hh := LambertDigits.Resonance.ZeroBlocks.supportProportion_tendsto_of_isMStar hstar
  have heq : LambertDigits.Resonance.ZeroBlocks.supportProportion d.absStar.coeff =
      LambertDigits.Resonance.ZeroBlocks.supportProportion d.coeff := by
    funext N
    exact d.supportProportion_absStar N
  rwa [heq] at hh

def nonzeroCappedTypeRange {a : ℕ} (d : GeneralLocalData a) (q P k : ℕ) : Finset LocalType :=
  (cappedSourceTypeRange d q P k).filter (fun T => typeWeight d T ≠ 0)

/-- The support can be approximated by finitely many nonzero-weight types,
with exactly the already established arithmetic exceptional error. -/
theorem supportProportion_nonzeroType_error {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) (P k N : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ P) :
    |LambertDigits.Resonance.ZeroBlocks.supportProportion d.coeff N -
      ∑ T ∈ nonzeroCappedTypeRange d q P k, sourceTypeFrequency d q T N| ≤
      badTypeError P k := by
  classical
  let F := nonzeroCappedTypeRange d q P k
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Ioc 0 N)
    (fun n => d.coeff n ≠ 0) (fun n => sourceType d q n ∈ F) (badType P k)
    (fun n hn hgood => by
      have hcap : sourceType d q n ∈ cappedSourceTypeRange d q P k := by
        rw [sourceType_eq_cappedSourceType d (mem_Ioc.mp hn).1 hS hgood]
        exact cappedSourceType_mem_range d hq P k n
      change d.coeff n ≠ 0 ↔
        sourceType d q n ∈ (cappedSourceTypeRange d q P k).filter (fun T => typeWeight d T ≠ 0)
      rw [mem_filter, and_iff_right hcap]
      exact (typeWeight_source_ne_zero_iff d q n).symm)
  rw [sourceTypeFrequency_sum]
  unfold LambertDigits.Resonance.ZeroBlocks.supportProportion LambertDigits.Resonance.ZeroBlocks.predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hNabs]
  convert (div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    (badType_prefix_mean_le P k N) using 1 <;> congr

/-- Every allowed signed local system has at least one actual type of
positive natural density with a nonzero rational jump. -/
theorem exists_typeDensity_pos_weight_ne_zero {a : ℕ} (d : GeneralLocalData a)
    {q : ℕ} (hq : 0 < q) :
    ∃ T : LocalType, 0 < typeDensity d q T ∧ typeWeight d T ≠ 0 := by
  classical
  by_contra hnone
  have hzero (T : LocalType) (hW : typeWeight d T ≠ 0) : typeDensity d q T = 0 := by
    by_contra hT
    exact hnone ⟨T, lt_of_le_of_ne (typeDensity_nonneg d q T) (Ne.symm hT), hW⟩
  obtain ⟨δ, hδ, hactual⟩ := d.supportProportion_tendsto_positive
  have herror (P k : ℕ) (hS : ∀ p ∈ d.S₀, p ≤ P) : δ ≤ badTypeError P k := by
    let F := nonzeroCappedTypeRange d q P k
    have hlim := tendsto_finsetSum (x := atTop) F
      (fun T hT => sourceTypeFrequency_tendsto d hq T)
    have hsum : (∑ T ∈ F, typeDensity d q T) = 0 := by
      apply sum_eq_zero
      intro T hT
      exact hzero T (mem_filter.mp hT).2
    rw [hsum] at hlim
    have hd := (hactual.sub hlim).abs
    have hbound := le_of_tendsto hd (Eventually.of_forall
      (fun N => supportProportion_nonzeroType_error d hq P k N hS))
    simpa only [sub_zero, abs_of_pos hδ] using hbound
  have hδzero : δ ≤ 0 := by
    apply ge_of_tendsto badTypeError_diagonal_tendsto_zero
    filter_upwards [eventually_ge_atTop (d.S₀.sup id)] with P hP
    exact herror P (2 * P) (fun p hp => (Finset.le_sup (f := id) hp).trans hP)
  exact (not_le_of_gt hδ) hδzero

#print axioms exists_typeDensity_pos_weight_ne_zero

end LambertDigits.Binary
