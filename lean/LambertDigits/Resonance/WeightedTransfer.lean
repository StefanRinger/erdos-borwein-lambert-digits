import LambertDigits.Resonance.WeightedLambert
import LambertDigits.Pisot.Geometry.Prefix
import LambertDigits.Applications.Extensions.NormalPowerTransfer
import LambertDigits.Resonance.ZeroBlocks.LambertCollection

/-! # Transfer of the lattice theorem to additive Lambert weights -/

noncomputable section
namespace LambertDigits.Resonance.WeightedLambert
open LambertDigits.Resonance.Lattice ZeroBlocks Digits.Foundation.BinaryObstruction

/-- Factor two is a digit shift in base two. -/
theorem remove_two {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (h : IsNormal (2 ^ r) (2 * x)) : IsNormal (2 ^ r) x := by
  have ht := (Applications.Extensions.normalIffPositivePower (by decide : 2 ≤ (2 : ℕ)) hr (2 * x)).mpr h
  apply (Applications.Extensions.normalIffPositivePower (by decide : 2 ≤ (2 : ℕ)) hr x).mp
  apply (Pisot.Geometry.isNormal_mul_pow_iff 2 1 x).mp
  simpa only [Nat.cast_ofNat, pow_one] using ht

/-- The exponent in the larger base is at least two, including when B = 2. -/
theorem single_not_normal {B : ℕ} (hB : 2 ≤ B)
    (hpow : ∃ r : ℕ, 1 ≤ r ∧ B = 2 ^ r) (p : ℕ) (hp : p.Prime) :
    ¬ IsNormal B (erdosBorwein (B ^ p)) := by
  obtain ⟨r, hr, hBr⟩ := hpow
  intro hn
  have h := (Applications.Extensions.normalIffPositivePower hB hp.pos (erdosBorwein (B ^ p))).mp hn
  rw [hBr, ← pow_mul] at h
  exact lambert_resonant_without_assumptions (hp.two_le.trans (Nat.le_mul_of_pos_left p hr)) h

/-- Apply the lattice proposition to both full weights and every admissible subseries. -/
theorem of_profiles (h : ProfilesOnLattice) : latticeLambertStatement := by
  intro B hB hpow
  have hsingle := single_not_normal hB hpow
  obtain ⟨r, hr, rfl⟩ := hpow
  obtain ⟨hΩ, hω, hQ⟩ := normal_doubled h hr
  exact ⟨remove_two hr hΩ, remove_two hr hω,
    weighted_cardDistinctFactors_eq_primeSum hB,
    fun Q hp hm => remove_two hr (hQ Q hp hm), modFour_twoSidedMass, hsingle⟩

end LambertDigits.Resonance.WeightedLambert
