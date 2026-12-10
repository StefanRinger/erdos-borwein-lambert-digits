import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! # A finite set of inseparable reductions

the nonzero integer resultant with the derivative
gives an explicit finite exceptional set. The proof uses the integral
Sylvester identity, so it does not require the derivative degree to be
preserved modulo the prime.
-/

noncomputable section
open Polynomial
open scoped Classical

namespace LambertDigits.NumberFields.Ideals

/-- The integral obstruction used to exclude inseparable reductions. -/
def separabilityObstruction (f : ℤ[X]) : ℤ := f.resultant f.derivative

theorem separabilityObstruction_ne_zero (f : ℤ[X])
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    separabilityObstruction f ≠ 0 := by
  have h := Polynomial.resultant_ne_zero (f.map (Int.castRingHom ℚ))
    ((f.map (Int.castRingHom ℚ)).derivative) hsep
  rw [Polynomial.derivative_map] at h
  rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
    Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),
    Polynomial.resultant_map_map] at h
  exact fun hz => h (by simp [separabilityObstruction] at hz ⊢; exact_mod_cast hz)

theorem separable_reduction_of_not_dvd (f : ℤ[X]) (hdegree : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ separabilityObstruction f) :
    (f.map (Int.castRingHom (ZMod p))).Separable := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd : (separabilityObstruction f : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr hgood
  obtain ⟨u, v, _, _, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    f f.derivative le_rfl le_rfl (Or.inl hdegree.ne')
  have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) huv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hm
  rw [Polynomial.separable_def, Polynomial.derivative_map]
  refine ⟨C ((separabilityObstruction f : ZMod p)⁻¹) * u.map (Int.castRingHom (ZMod p)),
    C ((separabilityObstruction f : ZMod p)⁻¹) * v.map (Int.castRingHom (ZMod p)), ?_⟩
  calc
    _ = C ((separabilityObstruction f : ZMod p)⁻¹) *
      (f.map (Int.castRingHom (ZMod p)) * u.map (Int.castRingHom (ZMod p)) +
      f.derivative.map (Int.castRingHom (ZMod p)) * v.map (Int.castRingHom (ZMod p))) := by
        ring
    _ = 1 := by
      rw [hm]
      change C ((separabilityObstruction f : ZMod p)⁻¹) *
        C (separabilityObstruction f : ZMod p) = 1
      rw [← map_mul]
      exact (congrArg (C : ZMod p → (ZMod p)[X]) (inv_mul_cancel₀ hd)).trans (map_one C)

/-- The actual finite exceptional prime set supplied by the resultant. -/
def inseparableReductionPrimes (f : ℤ[X]) : Finset ℕ :=
  (separabilityObstruction f).natAbs.primeFactors

theorem separable_reduction_of_not_mem (f : ℤ[X]) (hdegree : 0 < f.natDegree)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    {p : ℕ} (hp : p.Prime) (hgood : p ∉ inseparableReductionPrimes f) :
    (f.map (Int.castRingHom (ZMod p))).Separable := by
  apply separable_reduction_of_not_dvd f hdegree hp
  intro hd
  apply hgood
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd,
    Int.natAbs_ne_zero.mpr (separabilityObstruction_ne_zero f hsep)⟩

end LambertDigits.NumberFields.Ideals
