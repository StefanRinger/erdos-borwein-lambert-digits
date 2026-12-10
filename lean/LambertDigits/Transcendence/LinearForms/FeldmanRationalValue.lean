import LambertDigits.Transcendence.LinearForms.FeldmanIntegrality
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Algebra.Ring.Subring.Basic

/-! # Rational Feldman values from formal binomial series

The recursive core is an elementary coefficient-closure
argument over subrings; no transcendence statement is assumed.
-/

noncomputable section

open scoped BigOperators
open PowerSeries

namespace LambertDigits.Transcendence.LinearForms

section Coefficients

variable {K : Type*} [CommRing K]

/-- Coefficients up to a fixed bound remain in the given subring
under taking powers. -/
theorem powerSeries_coeff_pow_mem_below (S : Subring K)
    (f : K⟦X⟧) (N : ℕ) (hf : ∀ n < N, coeff n f ∈ S)
    (k n : ℕ) (hn : n < N) : coeff n (f ^ k) ∈ S := by
  induction k generalizing n with
  | zero =>
      rw [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ k ih =>
      rw [pow_succ, coeff_mul]
      apply S.sum_mem
      intro p hp
      apply S.mul_mem
      · exact ih p.1 ((Finset.HasAntidiagonal.antidiagonal.fst_le hp).trans_lt hn)
      · exact hf p.2 ((Finset.HasAntidiagonal.antidiagonal.snd_le hp).trans_lt hn)

/-- At degree N, a nonlinear power of a series with zero constant
coefficient uses only lower coefficients. -/
theorem powerSeries_coeff_nonlinear_pow_mem (S : Subring K)
    (f : K⟦X⟧) (N j : ℕ) (hf0 : coeff 0 f = 0)
    (hf : ∀ n < N, coeff n f ∈ S) : coeff N (f ^ (j + 2)) ∈ S := by
  have hc0 : constantCoeff f = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hf0
  rw [show j + 2 = (j + 1) + 1 by omega, pow_succ, coeff_mul]
  apply S.sum_mem
  intro p hp
  by_cases hp0 : p.1 = 0
  · simp only [hp0, coeff_zero_eq_constantCoeff_apply, map_pow, hc0,
      zero_pow (by omega : j + 1 ≠ 0), zero_mul]
    exact S.zero_mem
  by_cases hp1 : p.2 = 0
  · simp only [hp1, hf0, mul_zero]
    exact S.zero_mem
  have hsum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
  apply S.mul_mem
  · exact powerSeries_coeff_pow_mem_below S f N hf (j + 1) p.1 (by omega)
  · exact hf p.2 (by omega)

/-- Recursive coefficient closure for G=H−Σ c_j G^(j+2).
The statement holds for arbitrary subrings and is not a Baker contract. -/
theorem powerSeries_coeff_mem_of_nonlinear_equation (S : Subring K)
    (G H : K⟦X⟧) (c : ℕ → K) (J : ℕ)
    (hG0 : coeff 0 G = 0)
    (hH : ∀ n : ℕ, coeff n H ∈ S)
    (hc : ∀ j < J, c j ∈ S)
    (hrec : G = H - ∑ j ∈ Finset.range J, C (c j) * G ^ (j + 2)) :
    ∀ n : ℕ, coeff n G ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hn := congrArg (coeff n) hrec
      rw [map_sub, map_sum] at hn
      rw [hn]
      apply S.sub_mem (hH n)
      apply S.sum_mem
      intro j hj
      rw [coeff_C_mul]
      exact S.mul_mem (hc j (Finset.mem_range.mp hj))
        (powerSeries_coeff_nonlinear_pow_mem S G n j hG0 ih)

end Coefficients

section Binomial

variable {F : Type*} [Field F] [CharZero F]

theorem feldmanDelta_eval_eq_multichoose (R : ℕ) (x : F) :
    (feldmanDelta F R).eval x = Ring.multichoose (x + 1) R := by
  have hfac : (R.factorial : F) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero R
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (x + 1) R
  rw [Polynomial.ascPochhammer_smeval_eq_eval] at hm
  simp only [nsmul_eq_mul] at hm
  simp only [feldmanDelta, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.taylor_eval]
  rw [← hm]
  field_simp

theorem choose_neg_eq_feldmanDelta (R : ℕ) (x : F) :
    Ring.choose (-(x + 1)) R = (-1 : F) ^ R * (feldmanDelta F R).eval x := by
  rw [Ring.choose_neg', ← feldmanDelta_eval_eq_multichoose]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

end Binomial

/-- A natural-number power of the binomial series multiplies its exponent. -/
theorem binomialSeries_nat_mul (r : ℚ) (Q : ℕ) :
    binomialSeries ℚ ((Q : ℚ) * r) = (binomialSeries ℚ r) ^ Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        binomialSeries_add, ih, pow_succ]

/-- Series with R-th coefficient Q^(2R)·Δ_R(s/Q). -/
def feldmanRationalSeries (Q s : ℕ) : ℚ⟦X⟧ :=
  rescale (-((Q : ℚ) ^ 2)) (binomialSeries ℚ (-((s : ℚ) / (Q : ℚ) + 1)))

theorem feldmanRationalSeries_coeff (Q s R : ℕ) :
    coeff R (feldmanRationalSeries Q s) =
      (Q : ℚ) ^ (2 * R) * (feldmanDelta ℚ R).eval ((s : ℚ) / (Q : ℚ)) := by
  rw [feldmanRationalSeries, coeff_rescale, binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one, choose_neg_eq_feldmanDelta]
  have hsign : (-1 : ℚ) ^ R * (-1 : ℚ) ^ R = 1 := by
    rw [← mul_pow]
    norm_num
  rw [neg_pow]
  calc
    _ = ((-1 : ℚ) ^ R * (-1 : ℚ) ^ R) * ((Q : ℚ) ^ 2) ^ R *
        (feldmanDelta ℚ R).eval ((s : ℚ) / (Q : ℚ)) := by ring
    _ = _ := by rw [hsign, one_mul, ← pow_mul]

theorem feldmanRationalSeries_constant (Q s : ℕ) :
    coeff 0 (feldmanRationalSeries Q s) = 1 := by
  rw [feldmanRationalSeries_coeff]
  simp [feldmanDelta]

/-- After scaling, the Q-th power has an integer exponent. -/
theorem feldmanRationalSeries_pow_coeff (Q s n : ℕ) (hQ : 0 < Q) :
    coeff n ((feldmanRationalSeries Q s) ^ Q) =
      (-((Q : ℚ) ^ 2)) ^ n *
        ((Ring.choose (-((s + Q : ℕ) : ℤ)) n : ℤ) : ℚ) := by
  have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  have he : (Q : ℚ) * (-((s : ℚ) / (Q : ℚ) + 1)) =
      -((s + Q : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [feldmanRationalSeries, ← map_pow, ← binomialSeries_nat_mul, he,
    coeff_rescale, binomialSeries_coeff]
  simp only [smul_eq_mul, mul_one]
  congr 1
  simpa only [Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast] using
    (Ring.map_choose (Int.castRingHom ℚ) (-((s + Q : ℕ) : ℤ)) n).symm

/-- The binomial remainder explicitly starts at the second power. -/
theorem one_add_pow_tail {A : Type*} [CommRing A]
    (x : A) (Q : ℕ) (hQ : 0 < Q) :
    (1 + x) ^ Q = 1 + (Q : A) * x +
      ∑ j ∈ Finset.range (Q - 1), ((Q.choose (j + 2) : ℕ) : A) * x ^ (j + 2) := by
  cases Q with
  | zero => omega
  | succ Q =>
      rw [add_comm (1 : A), add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        pow_one, Nat.choose_one_right, Nat.add_sub_cancel]
      have hs : (∑ j ∈ Finset.range Q,
          x ^ (j + 1 + 1) * ((Q + 1).choose (j + 1 + 1) : A)) =
          ∑ j ∈ Finset.range Q,
            ((Q + 1).choose (j + 2) : A) * x ^ (j + 2) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Nat.add_assoc]
        ring
      rw [hs]
      ac_rfl

/-- Quadratic scaling makes the linear coefficient exactly one. -/
theorem one_add_scaled_pow_sub {A : Type*} [CommRing A]
    (g : A) (Q : ℕ) (hQ : 0 < Q) :
    (1 + (Q : A) * g) ^ Q - 1 = (Q : A) ^ 2 *
      (g + ∑ j ∈ Finset.range (Q - 1),
        ((Q.choose (j + 2) : ℕ) : A) * (Q : A) ^ j * g ^ (j + 2)) := by
  have hs : (∑ j ∈ Finset.range (Q - 1),
      ((Q.choose (j + 2) : ℕ) : A) * ((Q : A) * g) ^ (j + 2)) =
      (Q : A) ^ 2 * ∑ j ∈ Finset.range (Q - 1),
        ((Q.choose (j + 2) : ℕ) : A) * (Q : A) ^ j * g ^ (j + 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow, pow_add]
    ring
  rw [one_add_pow_tail _ Q hQ, hs]
  ring

/-- Normalized series for the elementary recursive conclusion. -/
def feldmanRationalG (Q s : ℕ) : ℚ⟦X⟧ :=
  C (Q : ℚ)⁻¹ * (feldmanRationalSeries Q s - 1)

def feldmanRationalH (Q s : ℕ) : ℚ⟦X⟧ :=
  C (((Q : ℚ) ^ 2)⁻¹) * ((feldmanRationalSeries Q s) ^ Q - 1)

theorem feldmanRationalG_constant (Q s : ℕ) : coeff 0 (feldmanRationalG Q s) = 0 := by
  simp only [feldmanRationalG, coeff_C_mul, map_sub, feldmanRationalSeries_constant,
    coeff_one, ite_true, sub_self, mul_zero]

theorem feldmanRationalSeries_eq_one_add (Q s : ℕ) (hQ : 0 < Q) :
    feldmanRationalSeries Q s = 1 + C (Q : ℚ) * feldmanRationalG Q s := by
  have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  unfold feldmanRationalG
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
  ring

theorem feldmanRationalG_equation (Q s : ℕ) (hQ : 0 < Q) :
    feldmanRationalG Q s = feldmanRationalH Q s -
      ∑ j ∈ Finset.range (Q - 1),
        C (((Q.choose (j + 2) : ℕ) : ℚ) * (Q : ℚ) ^ j) *
          (feldmanRationalG Q s) ^ (j + 2) := by
  have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  have hF := feldmanRationalSeries_eq_one_add Q s hQ
  have hcancel : C (((Q : ℚ) ^ 2)⁻¹) * (Q : ℚ⟦X⟧) ^ 2 = 1 := by
    have hc := congrArg (C : ℚ →+* ℚ⟦X⟧) (inv_mul_cancel₀ (pow_ne_zero 2 hq))
    simpa only [map_mul, map_pow, map_natCast, map_one] using hc
  have hH : feldmanRationalH Q s = feldmanRationalG Q s +
      ∑ j ∈ Finset.range (Q - 1),
        C (((Q.choose (j + 2) : ℕ) : ℚ) * (Q : ℚ) ^ j) *
          (feldmanRationalG Q s) ^ (j + 2) := by
    unfold feldmanRationalH
    rw [hF]
    simp only [map_natCast]
    rw [one_add_scaled_pow_sub _ Q hQ, ← mul_assoc, hcancel, one_mul]
    simp only [map_mul, map_pow, map_natCast]
  exact (eq_sub_iff_add_eq).mpr hH.symm

/-- The known integer exponent makes the normalized series on
the right integral. The zero point is handled separately. -/
theorem feldmanRationalH_coeff_int (Q s n : ℕ) (hQ : 0 < Q) :
    ∃ z : ℤ, coeff n (feldmanRationalH Q s) = (z : ℚ) := by
  have hq : (Q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  cases n with
  | zero =>
      refine ⟨0, ?_⟩
      rw [feldmanRationalH, coeff_C_mul, map_sub,
        feldmanRationalSeries_pow_coeff Q s 0 hQ]
      simp
  | succ n =>
      refine ⟨(-1 : ℤ) ^ (n + 1) * (Q : ℤ) ^ (2 * n) *
        Ring.choose (-((s + Q : ℕ) : ℤ)) (n + 1), ?_⟩
      rw [feldmanRationalH, coeff_C_mul, map_sub,
        feldmanRationalSeries_pow_coeff Q s (n + 1) hQ]
      simp only [coeff_one, Nat.succ_ne_zero, ite_false, sub_zero,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      have hp : ((Q : ℚ) ^ 2)⁻¹ * (-((Q : ℚ) ^ 2)) ^ (n + 1) =
          (-1 : ℚ) ^ (n + 1) * (Q : ℚ) ^ (2 * n) := by
        calc
          _ = (((Q : ℚ) ^ 2)⁻¹ * (Q : ℚ) ^ 2) *
              (-1 : ℚ) ^ (n + 1) * ((Q : ℚ) ^ 2) ^ n := by
                rw [neg_pow, pow_succ ((Q : ℚ) ^ 2)]
                ring
          _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hq), one_mul, ← pow_mul]
      rw [← mul_assoc, hp]

/-- Every coefficient of the implicitly normalized series is an integer. -/
theorem feldmanRationalG_coeff_int (Q s n : ℕ) (hQ : 0 < Q) :
    ∃ z : ℤ, coeff n (feldmanRationalG Q s) = (z : ℚ) := by
  let S : Subring ℚ := (Int.castRingHom ℚ).range
  have hH : ∀ m : ℕ, coeff m (feldmanRationalH Q s) ∈ S := by
    intro m
    obtain ⟨z, hz⟩ := feldmanRationalH_coeff_int Q s m hQ
    exact ⟨z, by simpa only [Int.coe_castRingHom] using hz.symm⟩
  have hc : ∀ j < Q - 1,
      ((Q.choose (j + 2) : ℕ) : ℚ) * (Q : ℚ) ^ j ∈ S := by
    intro j _
    refine ⟨((Q.choose (j + 2) : ℕ) : ℤ) * (Q : ℤ) ^ j, ?_⟩
    simp
  have hG := powerSeries_coeff_mem_of_nonlinear_equation S
    (feldmanRationalG Q s) (feldmanRationalH Q s)
    (fun j => ((Q.choose (j + 2) : ℕ) : ℚ) * (Q : ℚ) ^ j) (Q - 1)
    (feldmanRationalG_constant Q s) hH hc (feldmanRationalG_equation Q s hQ) n
  obtain ⟨z, hz⟩ := hG
  exact ⟨z, by simpa only [Int.coe_castRingHom] using hz.symm⟩

/-- The scalar denominator form at nonnegative rational nodes. -/
theorem feldmanDelta_rational_denominator_rat (R Q s : ℕ) (hQ : 0 < Q) :
    ∃ z : ℤ,
      (Q : ℚ) ^ (2 * R) * (feldmanDelta ℚ R).eval ((s : ℚ) / (Q : ℚ)) = (z : ℚ) := by
  rw [← feldmanRationalSeries_coeff]
  by_cases hR : R = 0
  · refine ⟨1, ?_⟩
    simp [hR, feldmanRationalSeries_constant]
  obtain ⟨z, hz⟩ := feldmanRationalG_coeff_int Q s R hQ
  refine ⟨(Q : ℤ) * z, ?_⟩
  rw [feldmanRationalSeries_eq_one_add Q s hQ, map_add, coeff_one,
    if_neg hR, zero_add, coeff_C_mul, hz]
  simp

/-- The same denominator in every field of characteristic zero. -/
theorem feldmanDelta_rational_denominator {F : Type*} [Field F] [CharZero F]
    (R Q s : ℕ) (hQ : 0 < Q) :
    ∃ z : ℤ,
      (Q : F) ^ (2 * R) * (feldmanDelta F R).eval ((s : F) / (Q : F)) = (z : F) := by
  obtain ⟨z, hz⟩ := feldmanDelta_rational_denominator_rat R Q s hQ
  refine ⟨z, ?_⟩
  rw [feldmanDelta_eval_eq_multichoose] at hz ⊢
  have hf := congrArg (algebraMap ℚ F) hz
  simpa only [map_mul, map_pow, map_natCast, map_intCast, Ring.map_multichoose,
    map_add, map_div₀, map_one] using hf

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.powerSeries_coeff_pow_mem_below
#print axioms LambertDigits.Transcendence.LinearForms.powerSeries_coeff_nonlinear_pow_mem
#print axioms LambertDigits.Transcendence.LinearForms.powerSeries_coeff_mem_of_nonlinear_equation
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_eval_eq_multichoose
#print axioms LambertDigits.Transcendence.LinearForms.choose_neg_eq_feldmanDelta
#print axioms LambertDigits.Transcendence.LinearForms.binomialSeries_nat_mul
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalSeries_coeff
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalSeries_constant
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalSeries_pow_coeff
#print axioms LambertDigits.Transcendence.LinearForms.one_add_pow_tail
#print axioms LambertDigits.Transcendence.LinearForms.one_add_scaled_pow_sub
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalG_constant
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalSeries_eq_one_add
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalG_equation
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalH_coeff_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanRationalG_coeff_int
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_rational_denominator_rat
#print axioms LambertDigits.Transcendence.LinearForms.feldmanDelta_rational_denominator
