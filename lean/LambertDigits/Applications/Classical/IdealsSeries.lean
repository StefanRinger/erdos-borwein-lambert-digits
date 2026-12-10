import LambertDigits.Applications.Classical.IdealsMStar
import LambertDigits.Applications.Classical.RealLambertTransformation

/-!
# The actual ideal Lambert series in every real base greater than one

Grouping by norm uses the actual finite norm fibers and the natural
sigma-fiber equivalence. Convergence follows from the proved polynomial
norm count; no Mertens theorem is assumed here. All positive divisors,
including one, are retained in the subsequent Lambert rearrangement.
-/

noncomputable section
open Finset
open scoped BigOperators NumberField Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

/-- The canonical equivalence from actual norm fibers to actual nonzero ideals. -/
def idealNormSigmaEquiv : (Σ n : ℕ, IdealNormFiber K n) ≃ NonzeroIntegralIdeal K :=
  Equiv.sigmaFiberEquiv (fun I : NonzeroIntegralIdeal K => I.1.absNorm)

theorem tsum_idealNormFiber_const (β : ℝ) (n : ℕ) :
    (∑' _I : IdealNormFiber K n, (1 : ℝ) / (β ^ n - 1)) =
      (idealNormCount K n : ℝ) / (β ^ n - 1) := by
  letI : Fintype (IdealNormFiber K n) := Fintype.ofFinite _
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    idealNormCount, Nat.card_eq_fintype_card]
  ring

/-- The grouped positive series is genuinely summable over the disjoint union of norm fibers. -/
theorem summable_idealNormSigma {β : ℝ} (hβ : 1 < β)
    (hc : Summable (fun n : ℕ => (idealNormCount K n : ℝ) / (β ^ n - 1))) :
    Summable (fun I : Σ n : ℕ, IdealNormFiber K n => (1 : ℝ) / (β ^ I.1 - 1)) := by
  apply (summable_sigma_of_nonneg (fun I =>
    div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (sub_nonneg.mpr (one_le_pow₀ hβ.le)))).mpr
  refine ⟨fun _n => Summable.of_finite, ?_⟩
  exact hc.congr fun n => (tsum_idealNormFiber_const K β n).symm

/-- Transfer convergence to the original ideal index set through the actual norm fibers. -/
theorem summable_idealLambert_of_normCount {β : ℝ} (hβ : 1 < β)
    (hc : Summable (fun n : ℕ => (idealNormCount K n : ℝ) / (β ^ n - 1))) :
    Summable (fun I : NonzeroIntegralIdeal K => (1 : ℝ) / (β ^ I.1.absNorm - 1)) := by
  apply (idealNormSigmaEquiv K).summable_iff.mp
  apply (summable_idealNormSigma K hβ hc).congr
  intro I
  change (1 : ℝ) / (β ^ I.1 - 1) = (1 : ℝ) / (β ^ I.2.1.1.absNorm - 1)
  rw [I.2.2]

/-- Exact norm grouping, justified by summability of the original series. -/
theorem idealLambertValue_eq_normCountSeries {β : ℝ} (hβ : 1 < β)
    (hc : Summable (fun n : ℕ => (idealNormCount K n : ℝ) / (β ^ n - 1))) :
    idealLambertValue K β =
      ∑' n : ℕ, (idealNormCount K n : ℝ) / (β ^ n - 1) := by
  calc
    idealLambertValue K β =
        ∑' I : Σ n : ℕ, IdealNormFiber K n,
          (1 : ℝ) / (β ^ I.2.1.1.absNorm - 1) :=
      ((idealNormSigmaEquiv K).tsum_eq
        (fun I : NonzeroIntegralIdeal K => (1 : ℝ) / (β ^ I.1.absNorm - 1))).symm
    _ = ∑' I : Σ n : ℕ, IdealNormFiber K n, (1 : ℝ) / (β ^ I.1 - 1) := by
      apply tsum_congr
      intro I
      rw [I.2.2]
    _ = ∑' n : ℕ, ∑' _I : IdealNormFiber K n, (1 : ℝ) / (β ^ n - 1) :=
      (summable_idealNormSigma K hβ hc).tsum_sigma
    _ = _ := tsum_congr (tsum_idealNormFiber_const K β)

/-- Actual polynomial ideal counting gives full Lambert convergence in every real base > 1. -/
theorem summable_idealNormCount_lambert {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ => (idealNormCount K n : ℝ) / (β ^ n - 1)) := by
  apply summable_real_lambert_of_polynomial_bound (C := 1)
    (e := Module.finrank ℚ K + 1) hβ (by norm_num)
  intro n hn
  simpa only [one_mul, Nat.cast_pow] using
    (show (idealNormCount K n : ℝ) ≤ ((n ^ (Module.finrank ℚ K + 1) : ℕ) : ℝ) from
      Nat.cast_le.mpr (idealNormCount_polynomial_le K hn))

/-- The literal ideal Lambert sum is absolutely convergent; no prime-density input is used. -/
theorem summable_idealLambertValue {β : ℝ} (hβ : 1 < β) :
    Summable (fun I : NonzeroIntegralIdeal K => (1 : ℝ) / (β ^ I.1.absNorm - 1)) :=
  summable_idealLambert_of_normCount K hβ (summable_idealNormCount_lambert K hβ)

theorem summable_norm_idealLambertValue {β : ℝ} (hβ : 1 < β) :
    Summable (fun I : NonzeroIntegralIdeal K => ‖(1 : ℝ) / (β ^ I.1.absNorm - 1)‖) :=
  (summable_idealLambertValue K hβ).norm

/-- Exact full divisor-coefficient transformation of the genuine ideal sum. -/
theorem idealLambertValue_eq_betaSeries {β : ℝ} (hβ : 1 < β) :
    idealLambertValue K β = LambertDigits.Pisot.Geometry.betaSeries β (idealDivisorCoefficients K) := by
  have hc := summable_idealNormCount_lambert K hβ
  rw [idealLambertValue_eq_normCountSeries K hβ hc,
    real_lambert_eq_divisor_series hβ hc, LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
  apply tsum_congr
  intro n
  simp only [idealDivisorCoefficients, Int.cast_natCast, idealDivisorCount]

/-- At integer bases this is the exact already used positive-index series definition. -/
theorem idealLambertValue_eq_seriesValue {B : ℕ} (hB : 2 ≤ B) :
    idealLambertValue K (B : ℝ) = LambertDigits.Resonance.ZeroBlocks.seriesValue B (idealDivisorCoefficients K) := by
  have hβ : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  rw [idealLambertValue_eq_betaSeries K hβ, LambertDigits.Pisot.Geometry.betaSeries_natCast]

#print axioms idealLambertValue_eq_normCountSeries
#print axioms summable_idealLambertValue
#print axioms summable_norm_idealLambertValue
#print axioms idealLambertValue_eq_betaSeries
#print axioms idealLambertValue_eq_seriesValue

end LambertDigits.Applications.Classical
