import LambertDigits.Transcendence.LinearForms.FeldmanBasis
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Feldman integrality at natural-number nodes

All sixteen axiom lists printed below contain
only permitted standard axioms.

First, Δ_R(n+L X) is shown
to have integer coefficients when L is a common multiple of 1,...,R. Powers are taken before differentiation. The denominator L^t therefore
suffices for the ordinary t-th derivative, independently of the power
of the Feldman polynomial.

Source of the intended denominator form: Cijsouw--Waldschmidt 1977, Lemma.
This module does not yet include rational evaluation points.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

variable {F : Type*} [Field F] [CharZero F]

/-- Exact binomial evaluation, with the existing Feldman definition. -/
theorem feldmanDelta_eval_nat (R n : ℕ) :
    (feldmanDelta F R).eval (n : F) = ((n + R).choose R : F) := by
  have hfac : (R.factorial : F) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero R
  simp only [feldmanDelta, eval_mul, eval_C, taylor_eval]
  rw [show (n : F) + 1 = ((n + 1 : ℕ) : F) by simp,
    ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- Natural-number shifts and arbitrary natural-number powers. -/
theorem feldmanBasis_eval_nat (R h ℓ n : ℕ) :
    (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ).eval (n : F) =
      (((n + h + R).choose R : F) ^ ℓ) := by
  simp only [eval_pow, eval_comp, eval_add, eval_X, eval_C]
  rw [← Nat.cast_add, feldmanDelta_eval_nat]

/-- Evaluation of the entire Feldman power basis lies in the image of ℤ. -/
theorem feldmanBasis_eval_nat_int (R h ℓ n : ℕ) :
    ∃ z : ℤ,
      (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ).eval (n : F) =
        (z : F) := by
  refine ⟨(((n + h + R).choose R : ℤ) ^ ℓ), ?_⟩
  simp only [feldmanBasis_eval_nat, Int.cast_pow, Int.cast_natCast]

/-- The normalized Pascal identity, in evaluation form. -/
theorem feldmanDelta_pascal_eval (R : ℕ) (z : F) :
    (feldmanDelta F (R + 1)).eval (z + 1) =
      (feldmanDelta F (R + 1)).eval z +
        (feldmanDelta F R).eval (z + 1) := by
  have hfac : (R.factorial : F) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero R
  have hsucc : ((R + 1 : ℕ) : F) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero R
  have hp := congrArg (fun P : F[X] => P.eval (z + 1))
    (ascPochhammer_succ_comp_X_add_one F R)
  simp only [eval_comp, eval_add, eval_X, eval_one, nsmul_eq_mul,
    eval_mul, eval_natCast] at hp
  simp only [feldmanDelta, eval_mul, eval_C, taylor_eval]
  rw [hp, Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- After scaling by a common multiple, Δ_R splits into linear
polynomials with integer coefficients. -/
theorem feldmanDelta_eval_scaled (R L : ℕ)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ R → m ∣ L) (z : F) :
    (feldmanDelta F R).eval ((L : F) * z) =
      ∏ m ∈ Finset.range R, ((((L / (m + 1) : ℕ) : F) * z) + 1) := by
  have hfac : (R.factorial : F) =
      ∏ m ∈ Finset.range R, ((m + 1 : ℕ) : F) := by
    exact_mod_cast Nat.factorial_eq_prod_range_add_one R
  rw [feldmanDelta_eval, hfac, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro m hm
  have hmR : m + 1 ≤ R := by
    have hmr := Finset.mem_range.mp hm
    omega
  have hm0 : ((m + 1 : ℕ) : F) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  have hmul : (((L / (m + 1) : ℕ) : F) * ((m + 1 : ℕ) : F)) = (L : F) := by
    exact_mod_cast Nat.div_mul_cancel (hL (m + 1) (by omega) hmR)
  apply (div_eq_iff hm0).mpr
  rw [← hmul]
  push_cast
  ring

/-- An explicit integer polynomial lift of the scaled basis. -/
theorem feldmanDelta_scaled_integral_lift (R L : ℕ)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ R → m ∣ L) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      (feldmanDelta F R).comp (C (L : F) * X) := by
  let Q : ℤ[X] := ∏ m ∈ Finset.range R,
    (C (((L / (m + 1) : ℕ) : ℤ)) * X + 1)
  refine ⟨Q, ?_⟩
  apply Polynomial.funext
  intro z
  simp only [Q, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, Polynomial.map_one, Int.coe_castRingHom,
    Int.cast_natCast, eval_prod, eval_add, eval_mul, eval_C, eval_X,
    eval_one, eval_comp]
  exact (feldmanDelta_eval_scaled R L hL z).symm

/-- Pascal gives all natural-number translations without new denominators. -/
theorem feldmanDelta_translated_scaled_integral_lift (N L : ℕ)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ N → m ∣ L) :
    ∀ n R : ℕ, R ≤ N →
      ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
        (feldmanDelta F R).comp (C (L : F) * X + C (n : F)) := by
  intro n
  induction n with
  | zero =>
      intro R hR
      obtain ⟨Q, hQ⟩ := feldmanDelta_scaled_integral_lift (F := F) R L
        (fun m hm hmR => hL m hm (hmR.trans hR))
      exact ⟨Q, by simpa using hQ⟩
  | succ n ihn =>
      intro R
      induction R with
      | zero =>
          intro _
          refine ⟨1, ?_⟩
          simp [feldmanDelta]
      | succ R ihR =>
          intro hR
          obtain ⟨P, hP⟩ := ihn (R + 1) hR
          obtain ⟨Q, hQ⟩ := ihR (by omega)
          refine ⟨P + Q, ?_⟩
          rw [Polynomial.map_add, hP, hQ]
          apply Polynomial.funext
          intro z
          simp only [eval_add, eval_comp, eval_mul, eval_C, eval_X]
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
            (feldmanDelta_pascal_eval (F := F) R ((L : F) * z + (n : F))).symm

/-- Natural-number powers are taken at the polynomial level. -/
theorem feldmanBasis_translated_scaled_integral_lift (R L h ℓ n : ℕ)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ R → m ∣ L) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ).comp
        (C (L : F) * X + C (n : F)) := by
  obtain ⟨Q, hQ⟩ := feldmanDelta_translated_scaled_integral_lift
    (F := F) R L hL (n + h) R le_rfl
  refine ⟨Q ^ ℓ, ?_⟩
  rw [Polynomial.map_pow, hQ, pow_comp, comp_assoc]
  simp only [add_comp, X_comp, C_comp, Nat.cast_add, C_add, add_assoc]

omit [CharZero F] in
/-- Derivative of an affine substitution, for ordinary derivatives. -/
theorem iterate_derivative_comp_affine (P : F[X]) (a b : F) (t : ℕ) :
    (Polynomial.derivative^[t]) (P.comp (C a * X + C b)) =
      C (a ^ t) * ((Polynomial.derivative^[t]) P).comp (C a * X + C b) := by
  induction t with
  | zero => simp
  | succ t ih =>
      simp only [Function.iterate_succ_apply', ih, derivative_C_mul,
        derivative_comp, derivative_add, derivative_C, derivative_X,
        add_zero, mul_one, pow_succ, C_mul, mul_assoc]

omit [CharZero F] in
/-- An integer affine polynomial lift gives the exact denominator L^t. -/
theorem scaled_iterate_derivative_eval_int (P : F[X]) (L n t : ℕ)
    (hP : ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      P.comp (C (L : F) * X + C (n : F))) :
    ∃ z : ℤ,
      (L : F) ^ t * ((Polynomial.derivative^[t]) P).eval (n : F) = (z : F) := by
  obtain ⟨Q, hQ⟩ := hP
  refine ⟨((Polynomial.derivative^[t]) Q).eval 0, ?_⟩
  have heval := congrArg
    (fun P : F[X] => ((Polynomial.derivative^[t]) P).eval 0) hQ
  rw [iterate_derivative_map, iterate_derivative_comp_affine] at heval
  simpa only [eval_zero_map, Int.coe_castRingHom, eval_mul, eval_C,
    eval_comp, eval_add, eval_X, mul_zero, zero_add] using heval.symm

/-- The least common multiple explicitly excludes zero. -/
def feldmanLcm (R : ℕ) : ℕ := (Finset.range R).lcm (fun m => m + 1)

@[simp] theorem feldmanLcm_zero : feldmanLcm 0 = 1 := by
  simp [feldmanLcm]

theorem dvd_feldmanLcm {R m : ℕ} (hm : 1 ≤ m) (hmR : m ≤ R) :
    m ∣ feldmanLcm R := by
  have hmem : m - 1 ∈ Finset.range R := by
    simp only [Finset.mem_range]
    omega
  have hd := Finset.dvd_lcm (s := Finset.range R) (f := fun j : ℕ => j + 1) hmem
  simpa only [feldmanLcm, Nat.sub_add_cancel hm] using hd

theorem feldmanLcm_pos (R : ℕ) : 0 < feldmanLcm R := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun m _ => Nat.succ_ne_zero m)

/-- Sharp derivative denominator: L_R^t, independent of the power ℓ. -/
theorem feldmanBasis_scaled_iterate_derivative_eval_nat_int (R h ℓ n t : ℕ) :
    ∃ z : ℤ,
      (feldmanLcm R : F) ^ t *
        ((Polynomial.derivative^[t])
          (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval (n : F) =
        (z : F) := by
  apply scaled_iterate_derivative_eval_int
  exact feldmanBasis_translated_scaled_integral_lift R (feldmanLcm R) h ℓ n
    (fun _ hm hmR => dvd_feldmanLcm hm hmR)

/-- The unpowered Feldman basis as an immediate specialization. -/
theorem feldmanDelta_scaled_iterate_derivative_eval_nat_int (R n t : ℕ) :
    ∃ z : ℤ,
      (feldmanLcm R : F) ^ t *
        ((Polynomial.derivative^[t]) (feldmanDelta F R)).eval (n : F) = (z : F) := by
  simpa only [Nat.cast_zero, C_0, add_zero, comp_X, pow_one] using
    feldmanBasis_scaled_iterate_derivative_eval_nat_int (F := F) R 0 1 n t

/-- Common denominator L_R^T for every derivative order t≤T. -/
theorem feldmanBasis_common_denominator_eval_nat_int
    (R h ℓ n t T : ℕ) (ht : t ≤ T) :
    ∃ z : ℤ,
      (feldmanLcm R : F) ^ T *
        ((Polynomial.derivative^[t])
          (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval (n : F) =
        (z : F) := by
  obtain ⟨z, hz⟩ :=
    feldmanBasis_scaled_iterate_derivative_eval_nat_int (F := F) R h ℓ n t
  refine ⟨(feldmanLcm R : ℤ) ^ (T - t) * z, ?_⟩
  rw [show (feldmanLcm R : F) ^ T =
    (feldmanLcm R : F) ^ (T - t) * (feldmanLcm R : F) ^ t by
      rw [← pow_add, Nat.sub_add_cancel ht], mul_assoc, hz]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_nat
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_eval_nat
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_eval_nat_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_pascal_eval
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_scaled
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_scaled_integral_lift
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_translated_scaled_integral_lift
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_translated_scaled_integral_lift
#print axioms LambertDigits.Transcendence.LinearForms.iterate_derivative_comp_affine
#print axioms LambertDigits.Transcendence.LinearForms.scaled_iterate_derivative_eval_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanLcm_zero
#print axioms LambertDigits.Transcendence.LinearForms.dvd_feldmanLcm
#print axioms LambertDigits.Transcendence.LinearForms.feldmanLcm_pos
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_scaled_iterate_derivative_eval_nat_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_scaled_iterate_derivative_eval_nat_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_common_denominator_eval_nat_int
