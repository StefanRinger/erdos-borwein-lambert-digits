import LambertDigits.Primes.ShortSums.MomentIntegral
import LambertDigits.Primes.ShortSums.FiniteEnergy

/-! # Finite fiber sizes of the first Korobov mean value -/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

def tupleFrequencies {I D : Type*} [Fintype I] (f : I → D → ℤ) (r : ℕ) :
    Finset (D → ℤ) := by
  classical
  exact univ.image (tupleFrequency f : (Fin r → I) → D → ℤ)

def tupleMultiplicity {I D : Type*} [Fintype I] (f : I → D → ℤ)
    (r : ℕ) (c : D → ℤ) : ℕ := by
  classical
  exact ((univ : Finset (Fin r → I)).filter (fun x => tupleFrequency f x = c)).card

theorem sum_tuple_frequency {I D : Type*} [Fintype I] (f : I → D → ℤ) (r : ℕ) :
    (∑ c ∈ tupleFrequencies f r, tupleMultiplicity f r c) = Fintype.card I ^ r := by
  classical
  have h := Finset.card_eq_sum_card_image (tupleFrequency f : (Fin r → I) → D → ℤ) univ
  simpa only [tupleFrequencies, tupleMultiplicity, card_univ, Fintype.card_fun,
    Fintype.card_fin] using h.symm

theorem sum_tuple_frequency_sq {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (r : ℕ) :
    (∑ c ∈ tupleFrequencies f r, tupleMultiplicity f r c ^ 2) = frequencyEnergy f r := by
  classical
  have h := fiber_energy_eq_sum_image (tupleFrequency f : (Fin r → I) → D → ℤ) univ
  calc
    _ = fiberEnergy (tupleFrequency f : (Fin r → I) → D → ℤ) univ := h.symm
    _ = _ := by
      unfold fiberEnergy frequencyEnergy
      congr 1
      ext xy
      simp

theorem fiber_energy_tuple {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (r : ℕ) :
    fiberEnergy (tupleFrequency f : (Fin r → I) → D → ℤ) univ = frequencyEnergy f r := by
  classical
  unfold fiberEnergy frequencyEnergy
  congr 1
  ext xy
  simp

theorem tuple_sum_group {I D : Type*} [Fintype I] (f : I → D → ℤ)
    (r : ℕ) (g : (D → ℤ) → ℂ) :
    (∑ x : Fin r → I, g (tupleFrequency f x)) =
      ∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℂ) * g c := by
  classical
  simpa only [tupleFrequencies, tupleMultiplicity, nsmul_eq_mul] using
    Finset.sum_comp (s := (univ : Finset (Fin r → I))) g (tupleFrequency f)

#print axioms sum_tuple_frequency
#print axioms sum_tuple_frequency_sq

end LambertDigits.Primes.ShortSums
