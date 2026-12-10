import LambertDigits.Transcendence.LinearForms.HermiteContourDecomposition
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Fixed partial fractions for distinct linear factors

The existing polynomial partial-fraction theorem is applied before any
evaluation. The quotient and principal-part coefficients therefore depend
only on the initial polynomial and nodes, not on the contour point.
-/

noncomputable section

open scoped BigOperators Classical
open Complex Polynomial

namespace LambertDigits.Transcendence.LinearForms

/-- Small auxiliary map: degree below that of a linear factor means constant. -/
theorem hermite_remainder_constant (p : ℂ[X]) (a : ℂ)
    (hp : p.degree < (X - C a).degree) : p = C (p.coeff 0) := by
  by_cases hz : p = 0
  · simp [hz]
  apply eq_C_of_natDegree_eq_zero
  have hn := (natDegree_lt_natDegree_iff hz).mpr hp
  simp only [natDegree_X_sub_C] at hn
  omega

/-- The actual polynomial identity with constant remainders, before any evaluation. -/
theorem hermite_partial_fraction_polynomial {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (a : ι → ℂ) (ha : Function.Injective a) (h : ℕ) :
    ∃ (q : ℂ[X]) (b : ι → Fin h → ℂ),
      P = q * (∏ i, (X - C (a i)) ^ h) +
        ∑ i, ∑ j, C (b i j) * (X - C (a i)) ^ j.val *
          ∏ k ∈ Finset.univ.erase i, (X - C (a k)) ^ h := by
  classical
  obtain ⟨q, r, hr, hP⟩ :=
    eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (s := Finset.univ) P
      (fun i _ => monic_X_sub_C (a i))
      (fun i _ j _ hij => pairwise_coprime_X_sub_C ha hij) (fun _ => h)
  refine ⟨q, fun i j => (r i j).coeff 0, ?_⟩
  convert hP using 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hermite_remainder_constant (r i j) (a i) (hr i (Finset.mem_univ i) j)]

/-- Fixed scalar partial fractions for every argument distinct from the nodes. -/
theorem hermite_partial_fractions {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (a : ι → ℂ) (ha : Function.Injective a) (h : ℕ) :
    ∃ (q : ℂ[X]) (b : ι → Fin h → ℂ), ∀ w : ℂ, (∀ i, w ≠ a i) →
      P.eval w / (∏ i, (w - a i) ^ h) =
        q.eval w + ∑ i, ∑ j, b i j / (w - a i) ^ (h - j.val) := by
  classical
  obtain ⟨q, b, hP⟩ := hermite_partial_fraction_polynomial P a ha h
  refine ⟨q, b, fun w hw => ?_⟩
  have hne (i : ι) : w - a i ≠ 0 := sub_ne_zero.mpr (hw i)
  have hD : (∏ i, (w - a i) ^ h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero h (hne i))
  have hev := congrArg (fun p : ℂ[X] => p.eval w) hP
  simp only [eval_add, eval_mul, eval_prod, eval_pow, eval_sub, eval_X,
    eval_C, eval_finsetSum] at hev
  rw [hev, add_div, mul_div_cancel_right₀ _ hD, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∏ k ∈ Finset.univ.erase i, (w - a k) ^ h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero h (hne k))
  rw [← Finset.mul_prod_erase (s := Finset.univ) (fun k => (w - a k) ^ h)
    (Finset.mem_univ i)]
  have hp : (w - a i) ^ h = (w - a i) ^ j.val * (w - a i) ^ (h - j.val) := by
    rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
  rw [hp]
  field_simp [hne i, he]

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.hermite_remainder_constant
#print axioms LambertDigits.Transcendence.LinearForms.hermite_partial_fraction_polynomial
#print axioms LambertDigits.Transcendence.LinearForms.hermite_partial_fractions
