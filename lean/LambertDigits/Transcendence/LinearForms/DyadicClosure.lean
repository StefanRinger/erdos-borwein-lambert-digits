import LambertDigits.Transcendence.LinearForms.FeldmanBasis
import LambertDigits.Transcendence.LinearForms.Closure

/-! # Dyadic CW conclusion through ordinary polynomial zeros

This conclusion uses only the already built Feldman basis and Mathlib's
zero count. It contains neither a Baker assumption nor an auxiliary-function
or extrapolation assumption. The required terminal zeros are explicit
hypotheses.

Source of the concluding scheme: Cijsouw--Waldschmidt 1977, the relevant section, Step 3. The exact finite index sets and the complete zero adapter are additionally
written out here. All eleven axiom lists contain
only permitted standard axioms.
-/

noncomputable section

open scoped BigOperators
open Polynomial

namespace LambertDigits.Transcendence.LinearForms

variable {F : Type*} [Field F] [CharZero F]

/-- The R translations and M positive powers of the Feldman basis. -/
def dyadicFeldmanBasis (R M : ℕ) (i : Fin R × Fin M) : F[X] :=
  ((feldmanDelta F R).comp (X + C ((i.1 : ℕ) : F))) ^ ((i.2 : ℕ) + 1)

/-- The polynomial remaining after the dyadic descent. -/
def dyadicFeldmanPolynomial (R M : ℕ) (c : Fin R × Fin M → F) : F[X] :=
  ∑ i, c i • dyadicFeldmanBasis R M i

theorem dyadicFeldmanBasis_natDegree_le (R M : ℕ) (i : Fin R × Fin M) :
    (dyadicFeldmanBasis (F := F) R M i).natDegree ≤ R * M := by
  rw [dyadicFeldmanBasis, natDegree_pow, natDegree_comp,
    feldmanDelta_natDegree, natDegree_X_add_C, mul_one]
  simpa only [Nat.mul_comm] using
    Nat.mul_le_mul_right R (Nat.succ_le_of_lt i.2.isLt)

theorem dyadicFeldmanPolynomial_natDegree_le (R M : ℕ)
    (c : Fin R × Fin M → F) :
    (dyadicFeldmanPolynomial R M c).natDegree ≤ R * M := by
  unfold dyadicFeldmanPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_smul_le (c i) _).trans
    (dyadicFeldmanBasis_natDegree_le R M i)

theorem dyadicFeldmanPolynomial_ne_zero (R M : ℕ)
    (c : Fin R × Fin M → F) (hc : ∃ i, c i ≠ 0) :
    dyadicFeldmanPolynomial R M c ≠ 0 := by
  intro hz
  obtain ⟨i, hi⟩ := hc
  exact hi ((Fintype.linearIndependent_iff.mp
    (feldmanBasis_linearIndependent (F := F) R M)) c hz i)

/-- More than RM distinct zeros are impossible. -/
theorem dyadic_feldman_roots_contradiction {R M N : ℕ}
    (c : Fin R × Fin M → F) (hc : ∃ i, c i ≠ 0)
    (x : Fin N → F) (hx : Function.Injective x)
    (hsize : R * M < N)
    (hzero : ∀ i, (dyadicFeldmanPolynomial R M c).eval (x i) = 0) : False := by
  apply dyadicFeldmanPolynomial_ne_zero R M c hc
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx hzero
  simpa only [Fintype.card_fin] using
    (dyadicFeldmanPolynomial_natDegree_le R M c).trans_lt hsize

/-- The odd numerators 1,3,... are divided by a fixed power of two. -/
def dyadicOddPoint (J N : ℕ) (i : Fin N) : F :=
  ((2 * (i : ℕ) + 1 : ℕ) : F) / (2 : F) ^ J

theorem dyadicOddPoint_injective (J N : ℕ) :
    Function.Injective (dyadicOddPoint (F := F) J N) := by
  intro i j hij
  have hden : (2 : F) ^ J ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcast : ((2 * (i : ℕ) + 1 : ℕ) : F) =
      ((2 * (j : ℕ) + 1 : ℕ) : F) := (div_left_inj' hden).mp hij
  have hnat : 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1 := by
    exact_mod_cast hcast
  apply Fin.ext
  omega

/-- Exact conclusion at all odd s < 2^J S.
The number of points used is floor((2^J S)/2). -/
theorem dyadic_feldman_odd_roots_contradiction {R M J S : ℕ}
    (c : Fin R × Fin M → F) (hc : ∃ i, c i ≠ 0)
    (hsize : R * M < (2 ^ J * S) / 2)
    (hzero : ∀ s : ℕ, s < 2 ^ J * S → Odd s →
      (dyadicFeldmanPolynomial R M c).eval ((s : F) / (2 : F) ^ J) = 0) :
    False := by
  apply dyadic_feldman_roots_contradiction c hc
    (dyadicOddPoint J ((2 ^ J * S) / 2)) (dyadicOddPoint_injective J _) hsize
  intro i
  have hi : 2 * (i : ℕ) + 1 < 2 ^ J * S := by
    have h := i.isLt
    omega
  exact hzero (2 * (i : ℕ) + 1) hi (odd_two_mul_add_one _)

/-- After J descents, both exponential indices lie below L/2^J. -/
def dyadicCoefficientSupport (R M L J : ℕ)
    (c : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F) : Prop :=
  ∀ (t : Fin R × Fin M) (i j : Fin (L + 1)),
    L < (i : ℕ) * 2 ^ J ∨ L < (j : ℕ) * 2 ^ J → c t i j = 0

/-- L < 2^J gives exactly that every index other than (0,0) vanishes. -/
theorem dyadic_terminal_support {R M L J : ℕ}
    (c : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F)
    (hsupport : dyadicCoefficientSupport R M L J c) (hL : L < 2 ^ J)
    (t : Fin R × Fin M) (i j : Fin (L + 1))
    (hij : i ≠ 0 ∨ j ≠ 0) : c t i j = 0 := by
  apply hsupport t i j
  rcases hij with hi | hj
  · left
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hmul : 2 ^ J ≤ (i : ℕ) * 2 ^ J := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ J)
        (Nat.one_le_iff_ne_zero.mpr hi0)
    exact hL.trans_le hmul
  · right
    have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    have hmul : 2 ^ J ≤ (j : ℕ) * 2 ^ J := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ J)
        (Nat.one_le_iff_ne_zero.mpr hj0)
    exact hL.trans_le hmul

theorem dyadic_terminal_slice_nonzero {R M L J : ℕ}
    (c : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F)
    (hsupport : dyadicCoefficientSupport R M L J c) (hL : L < 2 ^ J)
    (hc : ∃ t i j, c t i j ≠ 0) : ∃ t, c t 0 0 ≠ 0 := by
  obtain ⟨t, i, j, h⟩ := hc
  have hi : i = 0 := by
    by_contra hi
    exact h (dyadic_terminal_support c hsupport hL t i j (Or.inl hi))
  have hj : j = 0 := by
    by_contra hj
    exact h (dyadic_terminal_support c hsupport hL t i j (Or.inr hj))
  subst i
  subst j
  exact ⟨t, h⟩

/-- Terminal support reduces every weighted sum to the (0,0)-slice. -/
theorem dyadic_terminal_sum {R M L J : ℕ}
    (c w : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F)
    (hsupport : dyadicCoefficientSupport R M L J c) (hL : L < 2 ^ J) :
    (∑ t, ∑ i, ∑ j, c t i j * w t i j) = ∑ t, c t 0 0 * w t 0 0 := by
  classical
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = ∑ j, c t 0 j * w t 0 j := by
      apply Finset.sum_eq_single (0 : Fin (L + 1))
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro j _
        rw [dyadic_terminal_support c hsupport hL t i j (Or.inl hi), zero_mul]
      · simp
    _ = c t 0 0 * w t 0 0 := by
      apply Finset.sum_eq_single (0 : Fin (L + 1))
      · intro j _ hj
        rw [dyadic_terminal_support c hsupport hL t 0 j (Or.inr hj), zero_mul]
      · simp

/-- The integer zero value of order r=k=0 at stage J.
At natural-number points, only natural-number powers of the bases are needed. -/
def dyadicExponentialValue (R M L J : ℕ)
    (c : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F)
    (u v : F) (s : ℕ) : F :=
  ∑ t, ∑ i, ∑ j, c t i j *
    ((dyadicFeldmanBasis R M t).eval ((s : F) / (2 : F) ^ J) *
      u ^ ((i : ℕ) * s) * v ^ ((j : ℕ) * s))

theorem dyadic_terminal_value_eq_polynomial {R M L J : ℕ}
    (c : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F)
    (hsupport : dyadicCoefficientSupport R M L J c) (hL : L < 2 ^ J)
    (u v : F) (s : ℕ) :
    dyadicExponentialValue R M L J c u v s =
      (dyadicFeldmanPolynomial R M (fun t => c t 0 0)).eval
        ((s : F) / (2 : F) ^ J) := by
  unfold dyadicExponentialValue
  rw [dyadic_terminal_sum c _ hsupport hL]
  simp [dyadicFeldmanPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul]

/-- Complete algebraic conclusion of the dyadic CW route.
Nontriviality, support, and terminal zeros are exactly the data that
the auxiliary function and extrapolation must provide. -/
theorem dyadic_terminal_contradiction {R M L J S : ℕ}
    (c : (Fin R × Fin M) → Fin (L + 1) → Fin (L + 1) → F)
    (u v : F)
    (hsupport : dyadicCoefficientSupport R M L J c)
    (hc : ∃ t i j, c t i j ≠ 0)
    (hL : L < 2 ^ J) (hsize : R * M < (2 ^ J * S) / 2)
    (hzero : ∀ s : ℕ, s < 2 ^ J * S → Odd s →
      dyadicExponentialValue R M L J c u v s = 0) : False := by
  apply dyadic_feldman_odd_roots_contradiction (fun t => c t 0 0)
    (dyadic_terminal_slice_nonzero c hsupport hL hc) hsize
  intro s hs hodd
  rw [← dyadic_terminal_value_eq_polynomial c hsupport hL u v s]
  exact hzero s hs hodd

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanBasis_natDegree_le
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanPolynomial_natDegree_le
#print axioms LambertDigits.Transcendence.LinearForms.dyadicFeldmanPolynomial_ne_zero
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_feldman_roots_contradiction
#print axioms LambertDigits.Transcendence.LinearForms.dyadicOddPoint_injective
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_feldman_odd_roots_contradiction
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_terminal_support
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_terminal_slice_nonzero
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_terminal_sum
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_terminal_value_eq_polynomial
#print axioms LambertDigits.Transcendence.LinearForms.dyadic_terminal_contradiction
