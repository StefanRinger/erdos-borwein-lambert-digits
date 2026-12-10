import LambertDigits.Foundations.Analytic.OriginalTailWindow
import LambertDigits.Foundations.Analytic.WeightedGeometricTail

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-weighted-tail (Equation 3.13), both literal averaged
original-mark tail bounds, with the original integer heights, all real
scales Y≥1, and B=c^r. The condition 0<n records the paper's positive
source indices; no source, window, height or midpoint is rounded. -/
theorem originalWeightedTailBound {r : ℕ} (hr : 1 ≤ r) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ R : ℕ,
      ((1 / Y) * (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2*Y⌋₊,
        ∑' n : ℕ, if 0 < n ∧ (m : ℤ)+R < d.height r n then
          |originalSourceWeight d r n| *
            ((c^r : ℕ) : ℝ)^((m : ℤ)-d.height r n) else 0) ≤
        C₃ * ∑' j : ℕ, if R < j then
          ((c^r : ℕ) : ℝ)^(-(j : ℤ))*(1+j/Y) else 0) ∧
      ((1 / Y) * (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2*Y⌋₊,
        ∑' n : ℕ, if 0 < n ∧ (m : ℤ)+R < d.height r n then
          |originalSourceWeight d r n| *
            ((c^r : ℕ) : ℝ)^((m : ℤ)-d.height r n) else 0) ≤
        C₄ * ((c^r : ℕ) : ℝ)^(-(R : ℤ))*(1+(R+1)/Y)) := by
  let B : ℝ := ((c^r : ℕ) : ℝ)
  let q := B⁻¹
  have hB : 2 ≤ B := by
    dsimp only [B]
    exact_mod_cast d.two_le_c.trans (Nat.le_self_pow (by omega : r ≠ 0) c)
  have hB0 : 0 < B := by linarith
  have hq0 : 0 ≤ q := inv_nonneg.mpr hB0.le
  have hq1 : q < 1 := by
    have he : q*B=1 := inv_mul_cancel₀ hB0.ne'
    nlinarith
  obtain ⟨A,hA,hwindow⟩ := originalTailWindowBound d hr
  obtain ⟨C,hC,hgeom⟩ := weightedGeometricTailBound hq0 hq1
  refine ⟨A,A*C,hA,mul_pos hA hC,?_⟩
  intro Y hY R
  have hsource (m n : ℕ) (hn : (m : ℤ)+R < d.height r n) :
      B^((m : ℤ)-d.height r n) = q^(d.height r n-m).toNat := by
    have hz : ((d.height r n-m).toNat : ℤ) = d.height r n-m :=
      Int.toNat_of_nonneg (by omega)
    have he : (m : ℤ)-d.height r n = -((d.height r n-m).toNat : ℤ) := by omega
    rw [he,zpow_neg,zpow_natCast,inv_pow]
  have hsum : (∑ m ∈ Ioc ⌊Y⌋₊ ⌊2*Y⌋₊,
        ∑' n : ℕ, if 0 < n ∧ (m : ℤ)+R < d.height r n then
          |originalSourceWeight d r n| * B^((m : ℤ)-d.height r n) else 0) =
      ∑ m ∈ Ioc ⌊Y⌋₊ ⌊2*Y⌋₊,
        ∑' n : ℕ, if 0 < n ∧ (m : ℤ)+R < d.height r n then
          |originalSourceWeight d r n| * q^(d.height r n-m).toNat else 0 := by
    apply sum_congr rfl
    intro m hm
    apply tsum_congr
    intro n
    by_cases hn : 0 < n ∧ (m : ℤ)+R < d.height r n
    · simp only [if_pos hn,hsource m n hn.2]
    · simp only [if_neg hn]
  have hgap (j : ℕ) : B^(-(j : ℤ)) = q^j := by
    simp only [zpow_neg,zpow_natCast,inv_pow,q]
  have hfirst := hwindow q Y hq0 hq1 hY R
  have hsecond := hgeom Y hY R
  constructor
  · change (1/Y)*_ ≤ A*(∑' j : ℕ, if R < j then B^(-(j : ℤ))*(1+j/Y) else 0)
    rw [hsum]
    simpa only [hgap] using hfirst
  · change (1/Y)*_ ≤ (A*C)*B^(-(R : ℤ))*(1+(R+1)/Y)
    rw [hsum,hgap]
    exact hfirst.trans (by nlinarith [mul_le_mul_of_nonneg_left hsecond hA.le])

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.originalWeightedTailBound
