import LambertDigits.Primes.ShortSums.KorobovFibers

/-! # Normalizing rotation factors and the exact first frequency grouping -/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem exists_korobov_rotation {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]
    (f : I → D → ℤ) (β : J → UnitAddTorus D) (r : ℕ) :
    ∃ ε : J → ℂ, (∀ j, ‖ε j‖ = 1) ∧
      (((∑ j : J, ‖∑ i : I, UnitAddTorus.mFourier (f i) (β j)‖ ^ r) : ℝ) : ℂ) =
        ∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℂ) *
          ∑ j : J, ε j * UnitAddTorus.mFourier c (β j) := by
  classical
  choose ε hε hrot using fun j : J => Complex.exists_norm_eq_mul_self
    ((∑ i : I, UnitAddTorus.mFourier (f i) (β j)) ^ r)
  refine ⟨ε, hε, ?_⟩
  calc
    _ = ∑ j : J, ε j * (∑ i : I, UnitAddTorus.mFourier (f i) (β j)) ^ r := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro j _
      simpa only [norm_pow] using hrot j
    _ = ∑ j : J, ∑ x : Fin r → I,
        ε j * UnitAddTorus.mFourier (tupleFrequency f x) (β j) := by
      simp_rw [m_fourier_sum_power, mul_sum]
    _ = ∑ x : Fin r → I, ∑ j : J,
        ε j * UnitAddTorus.mFourier (tupleFrequency f x) (β j) := sum_comm
    _ = _ := tuple_sum_group f r
      (fun c => ∑ j : J, ε j * UnitAddTorus.mFourier c (β j))

#print axioms exists_korobov_rotation

end LambertDigits.Primes.ShortSums
