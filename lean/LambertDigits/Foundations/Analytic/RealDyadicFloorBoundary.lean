import LambertDigits.Normality.Divergence.ZeroFirstException
import LambertDigits.Foundations.Analytic.RealZeroScales
import LambertDigits.Arithmetic.Model.Positions

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks

/-- Paper: zero:exc, counting on the actual real dyadic source.
-/
def realDyadicFrequency (P : ℕ → Prop) (N : ℝ) : ℝ :=
  (((LambertDigits.Arithmetic.Model.sample N).filter P).card : ℝ) / N

/-- Paper: zero:exc, only the counting endpoint is rounded; the predicate is unchanged.
-/
theorem realDyadicFrequencyFloorBound (P : ℕ → Prop) {N : ℝ} (hN : 1 ≤ N) :
    realDyadicFrequency P N ≤ dyadicFrequency P ⌊N⌋₊ + 2 / N := by
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hM : 0 < ⌊N⌋₊ := Nat.floor_pos.mpr hN
  have hMr : (0 : ℝ) < ⌊N⌋₊ := by exact_mod_cast hM
  have hMf : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hNp.le
  have hNupper : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  have h2upper : ⌊2 * N⌋₊ ≤ 2 * ⌊N⌋₊ + 2 := by
    apply Nat.le_of_lt
    apply (Nat.floor_lt (by positivity : 0 ≤ 2 * N)).mpr
    push_cast
    linarith
  have hsub : (LambertDigits.Arithmetic.Model.sample N).filter P ⊆
      (Ioc ⌊N⌋₊ (2 * ⌊N⌋₊)).filter P ∪ Ioc (2 * ⌊N⌋₊) (2 * ⌊N⌋₊ + 2) := by
    intro n hn
    obtain ⟨hnI, hP⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnI
    by_cases h : n ≤ 2 * ⌊N⌋₊
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, h⟩, hP⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, hhi.trans h2upper⟩)
  have hcard : ((LambertDigits.Arithmetic.Model.sample N).filter P).card ≤
      ((Ioc ⌊N⌋₊ (2 * ⌊N⌋₊)).filter P).card + 2 := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using hh
  have hcardR : (((LambertDigits.Arithmetic.Model.sample N).filter P).card : ℝ) ≤
      (((Ioc ⌊N⌋₊ (2 * ⌊N⌋₊)).filter P).card : ℝ) + 2 := by exact_mod_cast hcard
  have hdiv := div_le_div_of_nonneg_right hcardR hNp.le
  rw [add_div] at hdiv
  exact hdiv.trans (add_le_add
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMr hMf) le_rfl)

/-- Paper: zero:exc, the active mass is exactly constant between integer endpoints.
-/
theorem activeMassFloorEq (P : Set ℕ) (N : ℝ) :
    activeMass P (⌊N⌋₊ : ℝ) = activeMass P N := by
  simp only [activeMass, activePrimeReciprocalSum, Nat.floor_natCast]

/-- Paper: zero:exc, exact floor invariance of the small cutoff and the site count only.
-/
theorem realZeroDiscreteScalesFloorEq (P : Set ℕ) (B : ℕ) (η N : ℝ) :
    zeroSmallCutoff P ⌊N⌋₊ = realZeroSmallCutoff P N ∧
      zeroSiteCount P B η ⌊N⌋₊ = realZeroSiteCount P B η N := by
  simp only [zeroSmallCutoff, zeroSiteCount, realZeroSmallCutoff, realZeroSiteCount,
    activeMassFloorEq, and_self]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.realDyadicFrequencyFloorBound
#print axioms LambertDigits.Foundations.Analytic.activeMassFloorEq
#print axioms LambertDigits.Foundations.Analytic.realZeroDiscreteScalesFloorEq
