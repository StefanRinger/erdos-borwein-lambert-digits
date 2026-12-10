import LambertDigits.Foundations.Analytic.RealCellGeometry
import LambertDigits.Foundations.Analytic.UnsharedRealSources

/-! The finite real cell enumeration uses the same signed row and physical
site as the real arithmetic-source and Ecap-record decoders. -/
namespace LambertDigits.Foundations.Analytic
noncomputable section
open Finset LambertDigits.Resonance.Geometry.Converse LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

/-- Paper: lem:coverage (Lemma F.18), a positive cell read has its unchanged signed row value.
-/
theorem realCellRowValue {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H) (r s : ℕ)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    ((ceilIndex r s + (realCellPosition angle μ vbar H c i).toNat : ℕ) : ℤ) =
      LambertDigits.Pisot.Transfer.activeRowsValue r s (realCellPosition angle μ vbar H c i) := by
  have hj := (realCellPositionBounds hangle hμ hv0 hvμ hH hc i).1
  simp only [Nat.cast_add, LambertDigits.Pisot.Transfer.activeRowsValue]
  rw [Int.toNat_of_nonneg (by omega)]
  rfl

/-- Paper: lem:coverage (Lemma F.18), actual cell bases and signed residue-row roughness agree.
-/
theorem realCellBaseIffSignedRough {angle μ : ℝ} {vbar c : ℤ} {L H : ℕ}
    (hangle : 0 < angle) (hμ : 0 ≤ μ) (hv0 : 0 ≤ vbar) (hvμ : (vbar : ℝ) < μ)
    (hH : 0 < H) (hc : c ∈ paperCellNumbers angle μ L H) (D r s : ℕ)
    (i : Fin (cellWindowLength angle μ vbar H c)) :
    i ∈ realCellBase D r s angle μ vbar H c ↔
      signedRowRough D r s (realCellPosition angle μ vbar H c i) := by
  simp only [realCellBase, mem_filter, mem_univ, true_and]
  have he := realCellRowValue hangle hμ hv0 hvμ hH hc r s i
  constructor
  · intro h p hp hpD hdiv
    apply h p hp hpD
    rw [← he] at hdiv
    exact_mod_cast hdiv
  · intro h p hp hpD hdiv
    apply h p hp hpD
    rw [← he]
    exact_mod_cast hdiv

/-- Paper: lem:coverage (Lemma F.18), within one dilation the actual physical cell sites are distinct.
-/
theorem realCellPhysicalSiteInjective (angle μ : ℝ) (vbar : ℤ) (H : ℕ)
    (c : ℤ) {r : ℕ} (hr : 0 < r) (s : ℕ) :
    Function.Injective (fun i : Fin (cellWindowLength angle μ vbar H c) =>
      LambertDigits.Pisot.Transfer.activeRowsOffset r s (realCellPosition angle μ vbar H c i)) := by
  intro i j hij
  apply realCellPositionInjective angle μ vbar H c
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  simpa only [LambertDigits.Pisot.Transfer.activeRowsOffset, add_right_inj, mul_right_inj' hrZ] using hij

end
end LambertDigits.Foundations.Analytic
