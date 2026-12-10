import LambertDigits.NumberFields.Galois.SeriesTerms
import LambertDigits.NumberFields.Galois.ResonanceLowerBounds

/-! The exact original source normal form, including zero and signed
marks. The Euclidean power calculation uses the proxy-identity argument, but the
exponent here is the original E(n), never t*omega(n). -/
noncomputable section
open scoped Classical BigOperators
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-normalform (Equation 3.2), the original weight
W(n)=U(n)c^rho(n), with rho=E(n) mod r. -/
def originalSourceWeight (r n : ℕ) : ℝ :=
  (d.unitMark n : ℝ) * (c : ℝ) ^ d.subcell r n

/-- Paper: eq:res-normalform (Equation 3.2), the literal term identity
with the original exponent, integer height and subcell. -/
theorem originalCoefficientNormalForm (r n : ℕ) :
    (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n =
      originalSourceWeight d r n *
        ((c ^ r : ℕ) : ℝ) ^ (-d.height r n) := by
  have hc0 : (c : ℝ) ≠ 0 := by
    exact_mod_cast (by have := d.two_le_c; omega : c ≠ 0)
  have hB0 : ((c ^ r : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hc0
  have hexp : (c : ℝ) ^ d.exponent n =
      (c : ℝ) ^ d.subcell r n *
        ((c ^ r : ℕ) : ℝ) ^ (d.exponent n / r) := by
    rw [LambertDigits.NumberFields.Galois.PartiallyActiveData.subcell, Nat.cast_pow,
      ← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [d.coeff_factor, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hexp]
  unfold originalSourceWeight LambertDigits.NumberFields.Galois.PartiallyActiveData.height
  rw [neg_sub, zpow_sub₀ hB0, zpow_natCast, zpow_natCast]
  ring

/-- Paper: eq:res-normalform (Equation 3.2), the original series
as the sum of its exact source weights at their actual heights. -/
theorem originalSeriesNormalForm (r : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff =
      ∑' n : ℕ+, originalSourceWeight d r n *
        ((c ^ r : ℕ) : ℝ) ^ (-d.height r n) := by
  apply tsum_congr
  intro n
  exact originalCoefficientNormalForm d r n

/-- Paper: eq:res-normalform (Equation 3.2), the literal support
restriction U(n)≠0 in the unrounded original source sum. -/
theorem originalSupportedSeriesNormalForm (r : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue (c ^ r) d.factors.coeff =
      ∑' n : {n : ℕ+ // d.unitMark n ≠ 0},
        originalSourceWeight d r n.val *
          ((c ^ r : ℕ) : ℝ) ^ (-d.height r n.val) := by
  rw [originalSeriesNormalForm d r]
  symm
  exact tsum_subtype_eq_of_support_subset (s := {n : ℕ+ | d.unitMark n ≠ 0})
    (f := fun n : ℕ+ => originalSourceWeight d r n *
      ((c ^ r : ℕ) : ℝ) ^ (-d.height r n)) (by
        intro n hn
        change d.unitMark n ≠ 0
        intro hz
        exact hn (by simp [originalSourceWeight, hz]))

/-- Paper: eq:res-normalform (Equation 3.2), absolute convergence
of the actual untruncated source normal form. -/
theorem originalSeriesNormalFormAbsolutelySummable {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun n : ℕ+ =>
      |originalSourceWeight d r n *
        ((c ^ r : ℕ) : ℝ) ^ (-d.height r n)|) := by
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow (by omega) c)
  have hs := (d.factors.summable_seriesTerms hB).norm
  apply hs.congr
  intro n
  rw [Real.norm_eq_abs, originalCoefficientNormalForm d r n]

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalCoefficientNormalForm
#print axioms LambertDigits.Foundations.Analytic.originalSeriesNormalForm
#print axioms LambertDigits.Foundations.Analytic.originalSupportedSeriesNormalForm
#print axioms LambertDigits.Foundations.Analytic.originalSeriesNormalFormAbsolutelySummable
