import LambertDigits.Transcendence.LinearForms.ParityIntersection
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Finite algebra for the Kummer parity step

This module handles affine moments, exact parity reindexing, and the
real half-lattice exponential formula. It does not assert the full
`LambertDigits.Transcendence.LinearForms.kummerParitySeparation`.
-/

noncomputable section

open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

/-- Shifting vanishing weighted moments over a commutative ring. -/
theorem weighted_moments_add_zero {ι F : Type*} [Fintype ι] [CommRing F]
    (w x : ι → F) (b : F) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ n → ∑ i, w i * x i ^ j = 0) :
    ∑ i, w i * (x i + b) ^ n = 0 := by
  classical
  simp_rw [add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc
    _ = (∑ i, w i * x i ^ j) * (b ^ (n - j) * (n.choose j : F)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h j hjn, zero_mul]

/-- The inverse binomial change of basis removes an affine direction factor. -/
theorem weighted_moments_affine_zero {ι F : Type*} [Fintype ι] [Field F]
    (w x : ι → F) (a b : F) (ha : a ≠ 0) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ n → ∑ i, w i * (a * x i + b) ^ j = 0) :
    ∑ i, w i * x i ^ n = 0 := by
  classical
  have hshift := weighted_moments_add_zero w (fun i => a * x i + b) (-b) n h
  have hz : a ^ n * (∑ i, w i * x i ^ n) = 0 := by
    calc
      _ = ∑ i, w i * ((a * x i + b) + -b) ^ n := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [add_neg_cancel_right, mul_pow]
        ring
      _ = 0 := hshift
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ha)

/-- Exact parity sum with zero extension outside the original Fin range. -/
theorem sum_fin_parity_extension {A : Type*} [AddCommMonoid A] (L : ℕ)
    (f : Fin (L + 1) → A) :
    (∑ i, f i) = ∑ ε : Fin 2, ∑ i : Fin (L + 1),
      if h : 2 * (i : ℕ) + (ε : ℕ) < L + 1 then
        f ⟨2 * (i : ℕ) + (ε : ℕ), h⟩ else 0 := by
  classical
  let e : Fin (L + 1) → Fin 2 × Fin (L + 1) :=
    fun i => (cwParityIndex (i : ℕ), cwHalfIndex i)
  let g : Fin 2 × Fin (L + 1) → A := fun a =>
    if h : 2 * (a.2 : ℕ) + (a.1 : ℕ) < L + 1 then
      f ⟨2 * (a.2 : ℕ) + (a.1 : ℕ), h⟩ else 0
  have he : Function.Injective e := by
    intro i j hij
    have hval := congrArg (fun a : Fin 2 × Fin (L + 1) =>
      2 * (a.2 : ℕ) + (a.1 : ℕ)) hij
    apply Fin.ext
    change 2 * (cwHalfIndex i : ℕ) + (cwParityIndex (i : ℕ) : ℕ) =
      2 * (cwHalfIndex j : ℕ) + (cwParityIndex (j : ℕ) : ℕ) at hval
    simpa only [cwParityIndex_decompose] using hval
  have hz : ∀ a ∉ Set.range e, g a = 0 := by
    intro a ha
    dsimp [g]
    split_ifs with h
    · exfalso
      apply ha
      let i : Fin (L + 1) := ⟨2 * (a.2 : ℕ) + (a.1 : ℕ), h⟩
      refine ⟨i, ?_⟩
      apply Prod.ext
      · apply Fin.ext
        change (2 * (a.2 : ℕ) + (a.1 : ℕ)) % 2 = (a.1 : ℕ)
        have hε := a.1.isLt
        omega
      · apply Fin.ext
        change (2 * (a.2 : ℕ) + (a.1 : ℕ)) / 2 = (a.2 : ℕ)
        have hε := a.1.isLt
        omega
    · rfl
  have hf : ∀ i, f i = g (e i) := by
    intro i
    have h : 2 * (cwHalfIndex i : ℕ) + (cwParityIndex (i : ℕ) : ℕ) < L + 1 := by
      rw [cwParityIndex_decompose]
      exact i.isLt
    dsimp only [e, g]
    rw [dif_pos h]
    congr 1
    apply Fin.ext
    exact (cwParityIndex_decompose i).symm
  simpa only [Fintype.sum_prod_type, g] using
    Fintype.sum_of_injective e he f g hz hf

/-- Exact parity reindexing twice. -/
theorem sum_fin_parity_extension_two {A : Type*} [AddCommMonoid A] (L : ℕ)
    (f : Fin (L + 1) → Fin (L + 1) → A) :
    (∑ i, ∑ j, f i j) =
      ∑ ε : Fin 2, ∑ δ : Fin 2, ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        if hi : 2 * (i : ℕ) + (ε : ℕ) < L + 1 then
          if hj : 2 * (j : ℕ) + (δ : ℕ) < L + 1 then
            f ⟨2 * (i : ℕ) + (ε : ℕ), hi⟩ ⟨2 * (j : ℕ) + (δ : ℕ), hj⟩
          else 0
        else 0 := by
  classical
  rw [sum_fin_parity_extension L (fun i => ∑ j, f i j)]
  apply Finset.sum_congr rfl
  intro ε _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 2 * (i : ℕ) + (ε : ℕ) < L + 1
  · simp only [dif_pos hi]
    exact sum_fin_parity_extension L _
  · simp [hi]

/-- Every weighted CW sum splits exactly into the four defined slices. -/
theorem cw_sum_parity_slices {F : Type*} [Ring F]
    (P : CWParameters) (c : CWCoefficients P)
    (w : (Fin P.R × Fin P.M) → ℕ → ℕ → F) :
    (∑ t, ∑ i : Fin (P.L + 1), ∑ j : Fin (P.L + 1),
      (c t i j : F) * w t (i : ℕ) (j : ℕ)) =
    ∑ e : Fin 2 × Fin 2, ∑ t, ∑ i : Fin (P.L + 1), ∑ j : Fin (P.L + 1),
      (cwParitySlice P c e.1 e.2 t i j : F) *
        w t (2 * (i : ℕ) + (e.1 : ℕ)) (2 * (j : ℕ) + (e.2 : ℕ)) := by
  classical
  conv_rhs => rw [Fintype.sum_prod_type]
  calc
    _ = ∑ t, ∑ ε : Fin 2, ∑ δ : Fin 2,
        ∑ i : Fin (P.L + 1), ∑ j : Fin (P.L + 1),
          (cwParitySlice P c ε δ t i j : F) *
            w t (2 * (i : ℕ) + (ε : ℕ)) (2 * (j : ℕ) + (δ : ℕ)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [sum_fin_parity_extension_two P.L
        (fun i j => (c t i j : F) * w t (i : ℕ) (j : ℕ))]
      apply Finset.sum_congr rfl
      intro ε _
      apply Finset.sum_congr rfl
      intro δ _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold cwParitySlice
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ε _
      rw [Finset.sum_comm]

/-- The individual positive base factor on the odd half-lattice. -/
theorem exp_odd_half_parity (u : ℝ) (hu : 0 < u) (i ε m : ℕ) :
    Real.exp ((((2 * i + ε : ℕ) : ℝ) * Real.log u) *
      (((2 * m + 1 : ℕ) : ℝ) / 2)) =
      u ^ (i * (2 * m + 1)) * u ^ (ε * m) * (Real.sqrt u) ^ ε := by
  have hexp :
      (((2 * i + ε : ℕ) : ℝ) * Real.log u) * (((2 * m + 1 : ℕ) : ℝ) / 2) =
      ((i * (2 * m + 1) : ℕ) : ℝ) * Real.log u +
        ((ε * m : ℕ) : ℝ) * Real.log u + (ε : ℝ) * (Real.log u / 2) := by
    push_cast
    ring
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_half, Real.exp_log hu]

/-- Both base factors, grouped by K-coefficient and radical monomial. -/
theorem exp_odd_half_parity_two (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (i j ε δ m : ℕ) :
    Real.exp (((((2 * i + ε : ℕ) : ℝ) * Real.log u) +
      (((2 * j + δ : ℕ) : ℝ) * Real.log v)) * (((2 * m + 1 : ℕ) : ℝ) / 2)) =
      (u ^ (i * (2 * m + 1)) * v ^ (j * (2 * m + 1))) *
      (u ^ (ε * m) * v ^ (δ * m)) * ((Real.sqrt u) ^ ε * (Real.sqrt v) ^ δ) := by
  rw [add_mul, Real.exp_add, exp_odd_half_parity u hu, exp_odd_half_parity v hv]
  ring

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.weighted_moments_add_zero
#print axioms LambertDigits.Transcendence.LinearForms.weighted_moments_affine_zero
#print axioms LambertDigits.Transcendence.LinearForms.sum_fin_parity_extension
#print axioms LambertDigits.Transcendence.LinearForms.sum_fin_parity_extension_two
#print axioms LambertDigits.Transcendence.LinearForms.cw_sum_parity_slices
#print axioms LambertDigits.Transcendence.LinearForms.exp_odd_half_parity
#print axioms LambertDigits.Transcendence.LinearForms.exp_odd_half_parity_two
