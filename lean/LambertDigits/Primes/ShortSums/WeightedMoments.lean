import LambertDigits.Primes.ShortSums.MomentIntegral

/-! # Weighted even Fourier moments as a finite difference sum -/

noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate

namespace LambertDigits.Primes.ShortSums

def tupleWeight {I : Type*} {s : ℕ} (ε : I → ℂ) (x : Fin s → I) : ℂ :=
  ∏ j : Fin s, ε (x j)

theorem mFourier_sum {I D : Type*} [Fintype D] (S : Finset I)
    (f : I → D → ℤ) (α : UnitAddTorus D) :
    UnitAddTorus.mFourier (∑ i ∈ S, f i) α =
      ∏ i ∈ S, UnitAddTorus.mFourier (f i) α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi, UnitAddTorus.mFourier_add, ih]

theorem weighted_m_fourier_sum_power {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (ε : I → ℂ) (s : ℕ) (α : UnitAddTorus D) :
    (∑ i : I, ε i * UnitAddTorus.mFourier (f i) α) ^ s =
      ∑ x : Fin s → I, tupleWeight ε x * UnitAddTorus.mFourier (tupleFrequency f x) α := by
  classical
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]
  congr 1
  exact (mFourier_sum univ (fun j => f (x j)) α).symm

theorem norm_tuple_weight_le_one {I : Type*} (ε : I → ℂ) (hε : ∀ i, ‖ε i‖ ≤ 1)
    {s : ℕ} (x : Fin s → I) : ‖tupleWeight ε x‖ ≤ 1 := by
  unfold tupleWeight
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hε _)

theorem weighted_moment_expansion {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (ε : I → ℂ) (s : ℕ) (α : UnitAddTorus D) :
    (((‖∑ i : I, ε i * UnitAddTorus.mFourier (f i) α‖ ^ (2 * s)) : ℝ) : ℂ) =
      ∑ xy : (Fin s → I) × (Fin s → I),
        (tupleWeight ε xy.1 * conj (tupleWeight ε xy.2)) *
          UnitAddTorus.mFourier (tupleFrequency f xy.1 - tupleFrequency f xy.2) α := by
  classical
  have hnorm (z : ℂ) : ((‖z‖ ^ (2 * s) : ℝ) : ℂ) = z ^ s * conj (z ^ s) := by
    rw [Nat.mul_comm 2 s, pow_mul, ← norm_pow]
    simp only [Complex.sq_norm, Complex.mul_conj]
  rw [hnorm, weighted_m_fourier_sum_power]
  simp only [map_sum, map_mul, Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg]
  ring

#print axioms weighted_moment_expansion

end LambertDigits.Primes.ShortSums
