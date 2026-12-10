import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Data.ZMod.Basic
import LambertDigits.NumberFields.Binary.TwistedIdeals.PeriodicCells

/-! # Exact congruence and periodicity of genuine integral norms -/
noncomputable section
open Finset NumberField
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals

/-- The actual algebraic norm respects congruence modulo every integer. -/
theorem algebraNorm_add_period_cast
    (S : Type*) [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]
    (M : ℕ) (x y : S) :
    (Algebra.norm ℤ (x + (M : ℤ) • y) : ZMod M) = (Algebra.norm ℤ x : ZMod M) := by
  let b := Module.Free.chooseBasis ℤ S
  let f := Int.castRingHom (ZMod M)
  change f (Algebra.norm ℤ (x + (M : ℤ) • y)) = f (Algebra.norm ℤ x)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b,
    f.map_det, f.map_det]
  congr 1
  ext i j
  simp only [map_add, map_zsmul, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
  simp [f, zsmul_eq_mul]

/-- Division by a fixed ideal norm turns congruence modulo `q*b` into
congruence modulo `q`, with actual exact divisibility. -/
theorem integer_quotient_cast_eq (q b : ℕ) (hb : b ≠ 0) (x y : ℤ)
    (hx : (b : ℤ) ∣ x) (hy : (b : ℤ) ∣ y)
    (hxy : (x : ZMod (q * b)) = (y : ZMod (q * b))) :
    (x / (b : ℤ) : ZMod q) = (y / (b : ℤ) : ZMod q) := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (q * b)).mp hxy
  have hdiv : (q : ℤ) ∣ v - u := by
    apply (mul_dvd_mul_iff_left hbz).mp
    convert hd using 1 <;> push_cast <;> ring
  rw [Int.mul_ediv_cancel_left u hbz, Int.mul_ediv_cancel_left v hbz]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub u v q).mpr hdiv

/-- The actual integral norm divided by a fixed divisor is periodic under
translations by `q*b` in any genuine integer-linear coordinate system. -/
theorem norm_quotient_weight_periodic
    (K : Type*) [Field K] [NumberField K] {d : ℕ}
    (T : (Fin d → ℤ) →ₗ[ℤ] 𝓞 K)
    (q b : ℕ) (hb : b ≠ 0)
    (hdiv : ∀ x, (b : ℤ) ∣ Algebra.norm ℤ (T x))
    (χ : ZMod q → ℝ) :
    ∀ z r, χ ((Algebra.norm ℤ (T (cellPoint (q * b) z r)) / (b : ℤ) : ℤ) : ZMod q) =
      χ ((Algebra.norm ℤ (T (fun i => (r i).val)) / (b : ℤ) : ℤ) : ZMod q) := by
  intro z r
  apply congr_arg χ
  apply integer_quotient_cast_eq q b hb _ _ (hdiv _) (hdiv _)
  have he : T (cellPoint (q * b) z r) =
      T (fun i => (r i).val) + ((q * b : ℕ) : ℤ) • T z := by
    rw [← map_zsmul, ← map_add]
    congr 1
    funext i
    simp [cellPoint, add_comm]
  rw [he]
  exact algebraNorm_add_period_cast (𝓞 K) (q * b) _ _

end LambertDigits.NumberFields.Binary.TwistedIdeals
