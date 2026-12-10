import LambertDigits.Binary.Foundations
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import LambertDigits.Resonance.ZeroBlocks.Growth
import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients

/-!
# Signed local data inherit the existing coefficient bounds

Taking absolute local values is a small adapter into the already checked
all-active `MStarData` class. Thus the general signed series uses the
existing polynomial growth and absolute convergence theorems.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Binary

def GeneralLocalData.absStar {a : ℕ} (d : GeneralLocalData a) :
    LambertDigits.Resonance.ZeroBlocks.MStarData a where
  two_le_a := d.two_le_a
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P₀ := {p : ℕ | Nat.Prime p ∧ p ∉ d.S₀}
  P₀_prime := fun _ hp => hp.1
  P₀_disjoint := by
    intro p hp
    exact hp.2
  G := fun p v => (d.G p v).natAbs
  H := fun p v => |d.H p v|
  G_zero := by
    intro p hp hnot
    rw [d.G_zero p hp hnot]
    rfl
  G_one_active := by
    intro p hp
    rw [d.G_one p hp.1 hp.2]
    exact Int.natAbs_natCast a
  G_one_inactive := by
    intro p hp hnot hnotactive
    exact (hnotactive ⟨hp, hnot⟩).elim
  H_zero := by
    intro p hp
    exact abs_ne_zero.mpr (d.H_zero p hp)
  K := d.K
  two_le_K := d.two_le_K
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hnot v
    simpa only [Nat.cast_natAbs, Int.cast_abs] using d.G_growth p hp hnot v
  H_growth := by
    intro p hp v
    simpa only [Int.cast_abs, abs_abs] using d.H_growth p hp v
  κ₀ := 1
  κ₀_pos := by norm_num
  active_mertens := by
    exact LambertDigits.Resonance.ZeroBlocks.activeMertens_primesOutside d.S₀ d.S₀_prime

theorem GeneralLocalData.absStar_coeff {a : ℕ} (d : GeneralLocalData a) (n : ℕ) :
    d.absStar.coeff n = |d.coeff n| := by
  simp [LambertDigits.Resonance.ZeroBlocks.MStarData.coeff, GeneralLocalData.absStar,
    GeneralLocalData.coeff, abs_mul, Finset.abs_prod]

theorem GeneralLocalData.polynomial_bound {a : ℕ} (d : GeneralLocalData a)
    {n : ℕ} (hn : 0 < n) :
    |(d.coeff n : ℝ)| ≤ (∏ p ∈ d.S₀, d.C p) * (n : ℝ) ^ ⌈d.K⌉₊ := by
  have h := d.absStar.polynomial_bound hn
  rw [GeneralLocalData.absStar_coeff, Int.cast_abs, abs_abs] at h
  exact h

/-- Absolute summability for the actual signed coefficient series. -/
theorem GeneralLocalData.summable_seriesTerms {a B : ℕ} (d : GeneralLocalData a)
    (hB : 2 ≤ B) :
    Summable (fun n : ℕ+ => (d.coeff (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)) := by
  have hs := LambertDigits.Resonance.ZeroBlocks.summable_seriesTerms hB
    (show LambertDigits.Resonance.ZeroBlocks.IsMStar a d.absStar.coeff from ⟨d.absStar, fun n hn => rfl⟩)
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_div,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (n : ℕ)),
    GeneralLocalData.absStar_coeff, Int.cast_abs]

#print axioms GeneralLocalData.absStar_coeff
#print axioms GeneralLocalData.polynomial_bound
#print axioms GeneralLocalData.summable_seriesTerms

end LambertDigits.Binary
