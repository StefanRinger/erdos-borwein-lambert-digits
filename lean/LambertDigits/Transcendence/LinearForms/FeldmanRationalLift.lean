import LambertDigits.Transcendence.LinearForms.FeldmanIntegrality
import LambertDigits.Transcendence.LinearForms.FeldmanRationalValue
import Mathlib.RingTheory.Binomial

/-! # Integer polynomial lift at rational Feldman nodes

In the general lifting theorem, the scalar denominator assertion remains
an explicit parameter. Chu--Vandermonde and Pascal produce the polynomial
lift from it. The concluding corollary applies the scalar series theorem,
which discharges this hypothesis.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

variable {F : Type*} [Field F] [CharZero F]

theorem feldmanDelta_eval_eq_ringChoose (R : ℕ) (z : F) :
    (feldmanDelta F R).eval z = Ring.choose (z + (R : F)) R := by
  simp [feldmanDelta, taylor_eval, Ring.choose_eq_smul,
    descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_cast,
    ascPochhammer_smeval_eq_eval, smul_eq_mul, mul_comm]

/-- Chu--Vandermonde in the Feldman form immediately required. -/
theorem feldmanDelta_vandermonde_eval (R : ℕ) (a x : F) :
    (feldmanDelta F R).eval (a + x) =
      ∑ k ∈ Finset.range (R + 1),
        (feldmanDelta F k).eval (a + ((R - k : ℕ) : F)) *
          (feldmanDelta F (R - k)).eval (x - ((R - k : ℕ) : F)) := by
  rw [feldmanDelta_eval_eq_ringChoose,
    show a + x + (R : F) = (a + (R : F)) + x by ring,
    Ring.add_choose_eq R (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij : ℕ × ℕ => Ring.choose (a + (R : F)) ij.1 * Ring.choose x ij.2) R]
  apply Finset.sum_congr rfl
  intro k hk
  have hkR : k ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [feldmanDelta_eval_eq_ringChoose, feldmanDelta_eval_eq_ringChoose,
    sub_add_cancel]
  have harg : a + ((R - k : ℕ) : F) + (k : F) = a + (R : F) := by
    rw [Nat.cast_sub hkR]
    ring
  rw [harg]

/-- The existing scaled lift is preserved under negative integer
shifts; Pascal gives the difference of two existing lifts. -/
theorem feldmanDelta_negative_translated_scaled_integral_lift (N L : ℕ)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ N → m ∣ L) :
    ∀ n R : ℕ, R ≤ N →
      ∃ P : ℤ[X], P.map (Int.castRingHom F) =
        (feldmanDelta F R).comp (C (L : F) * X - C (n : F)) := by
  intro n
  induction n with
  | zero =>
      intro R hR
      obtain ⟨P, hP⟩ := feldmanDelta_scaled_integral_lift (F := F) R L
        (fun m hm hmR => hL m hm (hmR.trans hR))
      exact ⟨P, by simpa using hP⟩
  | succ n ih =>
      intro R hR
      cases R with
      | zero =>
          exact ⟨1, by simp [feldmanDelta]⟩
      | succ R =>
          obtain ⟨P, hP⟩ := ih (R + 1) hR
          obtain ⟨Q, hQ⟩ := ih R (by omega)
          refine ⟨P - Q, ?_⟩
          rw [Polynomial.map_sub, hP, hQ]
          apply Polynomial.funext
          intro z
          simp only [eval_sub, eval_comp, eval_mul, eval_C, eval_X,
            Nat.cast_add, Nat.cast_one]
          have h := feldmanDelta_pascal_eval (F := F) R
            ((L : F) * z - ((n : F) + 1))
          rw [show (L : F) * z - ((n : F) + 1) + 1 =
            (L : F) * z - (n : F) by ring] at h
          exact (sub_eq_iff_eq_add).mpr h

/-- The scalar denominator Q^(2k) for all k≤R gives the entire
polynomial lift with common denominator Q^(2R), without increasing the exponent. -/
theorem feldmanDelta_rational_scaled_integral_lift_of_scalar
    (R L Q s : ℕ) (hQ : 1 ≤ Q)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ R → m ∣ L)
    (hden : ∀ k : ℕ, k ≤ R → ∀ t : ℕ, ∃ z : ℤ,
      (Q : F) ^ (2 * k) *
        (feldmanDelta F k).eval ((t : F) / (Q : F)) = (z : F)) :
    ∃ P : ℤ[X], P.map (Int.castRingHom F) =
      C ((Q : F) ^ (2 * R)) *
        (feldmanDelta F R).comp (C (L : F) * X + C ((s : F) / (Q : F))) := by
  classical
  have hQ0 : (Q : F) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hQ
  let f : ℕ → F[X] := fun k =>
    C ((Q : F) ^ (2 * R) *
      (feldmanDelta F k).eval ((s : F) / (Q : F) + ((R - k : ℕ) : F))) *
        (feldmanDelta F (R - k)).comp
          (C (L : F) * X - C ((R - k : ℕ) : F))
  have hlift : (∑ k ∈ Finset.range (R + 1), f k) ∈
      (Polynomial.mapRingHom (Int.castRingHom F)).range := by
    apply Subring.sum_mem
    intro k hk
    have hkR : k ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    obtain ⟨z, hz⟩ := hden k hkR (s + Q * (R - k))
    have hrat : ((s + Q * (R - k) : ℕ) : F) / (Q : F) =
        (s : F) / (Q : F) + ((R - k : ℕ) : F) := by
      push_cast
      field_simp [hQ0]
    rw [hrat] at hz
    have hpow : (Q : F) ^ (2 * R) =
        (Q : F) ^ (2 * (R - k)) * (Q : F) ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    have hscalar : (Q : F) ^ (2 * R) *
        (feldmanDelta F k).eval ((s : F) / (Q : F) + ((R - k : ℕ) : F)) =
        (((Q : ℤ) ^ (2 * (R - k)) * z : ℤ) : F) := by
      rw [hpow, mul_assoc, hz]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    obtain ⟨P, hP⟩ := feldmanDelta_negative_translated_scaled_integral_lift
      (F := F) R L hL (R - k) (R - k) (Nat.sub_le R k)
    apply RingHom.mem_range.mpr
    refine ⟨C ((Q : ℤ) ^ (2 * (R - k)) * z) * P, ?_⟩
    change (C ((Q : ℤ) ^ (2 * (R - k)) * z) * P).map (Int.castRingHom F) = f k
    simp only [Polynomial.map_mul, map_C, Int.coe_castRingHom, hP, f, hscalar]
  obtain ⟨P, hP⟩ := RingHom.mem_range.mp hlift
  refine ⟨P, hP.trans ?_⟩
  apply Polynomial.funext
  intro z
  simp only [f, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_add, eval_X]
  rw [show (L : F) * z + (s : F) / (Q : F) =
    (s : F) / (Q : F) + (L : F) * z by ring,
    feldmanDelta_vandermonde_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Closed version: the separately established scalar series theorem
supplies all values required in the finite Vandermonde sum. -/
theorem feldmanDelta_rational_scaled_integral_lift
    (R L Q s : ℕ) (hQ : 0 < Q)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ R → m ∣ L) :
    ∃ P : ℤ[X], P.map (Int.castRingHom F) =
      C ((Q : F) ^ (2 * R)) *
        (feldmanDelta F R).comp (C (L : F) * X + C ((s : F) / (Q : F))) := by
  apply feldmanDelta_rational_scaled_integral_lift_of_scalar R L Q s
    (Nat.succ_le_iff.mpr hQ) hL
  intro k _ t
  exact feldmanDelta_rational_denominator k Q t hQ

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_eq_ringChoose
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_vandermonde_eval
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_negative_translated_scaled_integral_lift
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_rational_scaled_integral_lift_of_scalar
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_rational_scaled_integral_lift
