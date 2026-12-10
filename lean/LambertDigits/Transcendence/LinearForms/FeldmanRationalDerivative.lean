import LambertDigits.Transcendence.LinearForms.FeldmanRationalLift

/-! # Powers and derivative denominators at rational nodes

The rational Feldman lift is concretely inserted into the universal
polynomial adapters; no denominator assumption remains.
-/

noncomputable section

open Polynomial

namespace LambertDigits.Transcendence.LinearForms

variable {F : Type*} [Field F]

/-- Ordinary derivatives of an integer affine polynomial lift. -/
theorem affine_scaled_iterate_derivative_eval_int
    (P : F[X]) (A L x : F) (t : ℕ)
    (hP : ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      C A * P.comp (C L * X + C x)) :
    ∃ z : ℤ, A * L ^ t * ((Polynomial.derivative^[t]) P).eval x = (z : F) := by
  obtain ⟨Q, hQ⟩ := hP
  refine ⟨((Polynomial.derivative^[t]) Q).eval 0, ?_⟩
  have heval := congrArg
    (fun V : F[X] => ((Polynomial.derivative^[t]) V).eval 0) hQ
  rw [iterate_derivative_map, iterate_derivative_C_mul,
    iterate_derivative_comp_affine] at heval
  simpa only [eval_zero_map, Int.coe_castRingHom, eval_mul, eval_C, eval_comp,
    eval_add, eval_X, mul_zero, zero_add, mul_assoc] using heval.symm

/-- The power is taken on the integer lift before differentiation. -/
theorem shifted_power_scaled_integral_lift
    (P : F[X]) (A L x h : F) (ℓ : ℕ)
    (hP : ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      C A * P.comp (C L * X + C (x + h))) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      C (A ^ ℓ) * ((P.comp (X + C h)) ^ ℓ).comp (C L * X + C x) := by
  obtain ⟨Q, hQ⟩ := hP
  refine ⟨Q ^ ℓ, ?_⟩
  rw [Polynomial.map_pow, hQ, mul_pow, pow_comp, comp_assoc]
  simp only [map_pow, add_comp, X_comp, C_comp, C_add, add_assoc]

/-- Combination of the two universal adapters. -/
theorem shifted_power_scaled_iterate_derivative_eval_int
    (P : F[X]) (A L x h : F) (ℓ t : ℕ)
    (hP : ∃ Q : ℤ[X], Q.map (Int.castRingHom F) =
      C A * P.comp (C L * X + C (x + h))) :
    ∃ z : ℤ, A ^ ℓ * L ^ t *
      ((Polynomial.derivative^[t]) ((P.comp (X + C h)) ^ ℓ)).eval x = (z : F) := by
  apply affine_scaled_iterate_derivative_eval_int
  exact shifted_power_scaled_integral_lift P A L x h ℓ hP

variable [CharZero F]

/-- Exact rational derivative denominator for a common multiple L. -/
theorem feldmanBasis_rational_derivative_denominator
    (R L Q h ℓ s t : ℕ) (hQ : 0 < Q)
    (hL : ∀ m : ℕ, 1 ≤ m → m ≤ R → m ∣ L) :
    ∃ z : ℤ, (Q : F) ^ (2 * R * ℓ) * (L : F) ^ t *
      ((Polynomial.derivative^[t])
        (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval
          ((s : F) / (Q : F)) = (z : F) := by
  have hq : (Q : F) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  have hshift : ((s + Q * h : ℕ) : F) / (Q : F) =
      (s : F) / (Q : F) + (h : F) := by
    push_cast
    field_simp
  obtain ⟨P, hP⟩ := feldmanDelta_rational_scaled_integral_lift
    (F := F) R L Q (s + Q * h) hQ hL
  rw [hshift] at hP
  have hD := shifted_power_scaled_iterate_derivative_eval_int
    (feldmanDelta F R) ((Q : F) ^ (2 * R)) (L : F)
    ((s : F) / (Q : F)) (h : F) ℓ t ⟨P, hP⟩
  simpa only [← pow_mul] using hD

/-- Specialization to the actual least common multiple. -/
theorem feldmanBasis_rational_lcm_derivative_denominator
    (R Q h ℓ s t : ℕ) (hQ : 0 < Q) :
    ∃ z : ℤ, (Q : F) ^ (2 * R * ℓ) * (feldmanLcm R : F) ^ t *
      ((Polynomial.derivative^[t])
        (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval
          ((s : F) / (Q : F)) = (z : F) := by
  exact feldmanBasis_rational_derivative_denominator R (feldmanLcm R) Q h ℓ s t hQ
    (fun _ hm hmR => dvd_feldmanLcm hm hmR)

/-- Common denominator for all powers ℓ≤M and derivatives t≤T. -/
theorem feldmanBasis_rational_common_denominator
    (R Q h ℓ M s t T : ℕ) (hQ : 0 < Q) (hℓ : ℓ ≤ M) (ht : t ≤ T) :
    ∃ z : ℤ, (Q : F) ^ (2 * R * M) * (feldmanLcm R : F) ^ T *
      ((Polynomial.derivative^[t])
        (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval
          ((s : F) / (Q : F)) = (z : F) := by
  obtain ⟨z, hz⟩ :=
    feldmanBasis_rational_lcm_derivative_denominator (F := F) R Q h ℓ s t hQ
  refine ⟨((Q : ℤ) ^ (2 * R * (M - ℓ)) *
    (feldmanLcm R : ℤ) ^ (T - t)) * z, ?_⟩
  have hQpow : (Q : F) ^ (2 * R * M) =
      (Q : F) ^ (2 * R * (M - ℓ)) * (Q : F) ^ (2 * R * ℓ) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hℓ]
  have hLpow : (feldmanLcm R : F) ^ T =
      (feldmanLcm R : F) ^ (T - t) * (feldmanLcm R : F) ^ t := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  calc
    _ = ((Q : F) ^ (2 * R * (M - ℓ)) * (feldmanLcm R : F) ^ (T - t)) *
        ((Q : F) ^ (2 * R * ℓ) * (feldmanLcm R : F) ^ t *
          ((Polynomial.derivative^[t])
            (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval
              ((s : F) / (Q : F))) := by
                rw [hQpow, hLpow]
                ring
    _ = _ := by
      rw [hz]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- The form Q^(2RM)L_R^t used in the half-lattice argument. -/
theorem feldmanBasis_rational_uniform_power_denominator
    (R Q h ℓ M s t : ℕ) (hQ : 0 < Q) (hℓ : ℓ ≤ M) :
    ∃ z : ℤ, (Q : F) ^ (2 * R * M) * (feldmanLcm R : F) ^ t *
      ((Polynomial.derivative^[t])
        (((feldmanDelta F R).comp (X + C (h : F))) ^ ℓ)).eval
          ((s : F) / (Q : F)) = (z : F) := by
  exact feldmanBasis_rational_common_denominator R Q h ℓ M s t t hQ hℓ le_rfl

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.affine_scaled_iterate_derivative_eval_int
#print axioms LambertDigits.Transcendence.LinearForms.shifted_power_scaled_integral_lift
#print axioms LambertDigits.Transcendence.LinearForms.shifted_power_scaled_iterate_derivative_eval_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_rational_derivative_denominator
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_rational_lcm_derivative_denominator
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_rational_common_denominator
#print axioms LambertDigits.Transcendence.LinearForms.feldmanBasis_rational_uniform_power_denominator
