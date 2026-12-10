import LambertDigits.Resonance.Natural.PureData
import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.Resonance.ZeroBlocks.FilterCoefficients

/-! # Fully active pure data as the literal partial data interface -/
noncomputable section
open scoped Classical
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.Resonance.Natural LambertDigits.Binary

/-- Paper: def:res-pure (Definition 3.1), cor:res-natural-conditional
(Corollary 3.10). Full activity is the set of primes outside the given
finite exceptional set; its Mertens coefficient is exactly one.
-/
def fullyActiveData {c t : ℕ} (d : PureLocalFactors c t) :
    LambertDigits.NumberFields.Galois.PartiallyActiveData c t where
  two_le_c := d.two_le_c
  one_le_t := d.one_le_t
  factors := {
    two_le_a := d.toGeneralLocalData.two_le_a
    S₀ := d.S₀
    S₀_prime := d.S₀_prime
    P₀ := LambertDigits.Resonance.ZeroBlocks.primesOutside d.S₀
    P₀_prime := fun _ hp => hp.1
    P₀_disjoint := fun _ hp => hp.2
    G := d.G
    H := d.H
    G_zero := d.G_zero
    G_one_active := fun p hp => d.G_one p hp.1 hp.2
    G_one_inactive := fun p hp hs hn => (hn ⟨hp, hs⟩).elim
    H_zero := d.H_zero
    K := d.toGeneralLocalData.K
    two_le_K := d.toGeneralLocalData.two_le_K
    C := d.toGeneralLocalData.C
    one_le_C := d.toGeneralLocalData.one_le_C
    G_growth := d.toGeneralLocalData.G_growth
    H_growth := d.toGeneralLocalData.H_growth
    κ₀ := 1
    κ₀_pos := by norm_num
    active_mertens := LambertDigits.Resonance.ZeroBlocks.activeMertens_primesOutside d.S₀ d.S₀_prime }
  e := d.e
  u := d.u
  factor := d.factor
  zero := d.zero
  unit := d.unit
  ordinary_zero := d.ordinary_zero
  ordinary_one_active := fun p hp => d.ordinary_one p hp.1 hp.2
  ordinary_one_inactive := fun p hp hs hn => (hn ⟨hp, hs⟩).elim
  C := d.C
  one_le_C := d.one_le_C
  exponent_ordinary := d.exponent_ordinary
  exponent_exceptional := d.exponent_exceptional
  unit_growth := d.unit_growth

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The data adapter leaves every original series coefficient unchanged.
-/
theorem fullyActiveData_coeff {c t : ℕ} (d : PureLocalFactors c t) (n : ℕ) :
    (fullyActiveData d).factors.coeff n = d.coeff n := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The physical exponent used to count pairs is unchanged.
-/
theorem fullyActiveData_exponent {c t : ℕ} (d : PureLocalFactors c t) (n : ℕ) :
    (fullyActiveData d).exponent n = d.toPureLocalData.exponent n := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The exact original unit mark is unchanged, before any reduction.
-/
theorem fullyActiveData_unitMark {c t : ℕ} (d : PureLocalFactors c t) (n : ℕ) :
    (fullyActiveData d).unitMark n = d.toPureLocalData.unitMark n := rfl

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
The marked Poisson circle model is definitionally the original pure model.
-/
theorem fullyActiveData_circleMeasure {c t : ℕ} (d : PureLocalFactors c t) (r ψ : ℕ) :
    (fullyActiveData d).circleMeasure r ψ =
      pureCircleMeasure (r := r) d.toPureLocalData ψ := rfl

end LambertDigits.Pairs.Arithmetic
