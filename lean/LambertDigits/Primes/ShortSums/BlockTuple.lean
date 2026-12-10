import LambertDigits.Primes.ShortSums.ProductMoment
import LambertDigits.Primes.ShortSums.ResidueClassesEnergy
import LambertDigits.Primes.ShortSums.IntervalFibers

/-!
# Splitting the moment tuples into two blocks

The first `k` variables are separated from the last `s`. A common residue
class of the last variables then forces the mixed congruences of the
first variables, each modulo `p^j`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

def blockTuple {I : Type*} (k s : ℕ)
    (u : (Fin k → I) × (Fin s → I)) : Fin (k + s) → I :=
  Fin.addCases u.1 u.2

theorem block_tuple_injective {I : Type*} (k s : ℕ) :
    Function.Injective (blockTuple (I := I) k s) := by
  intro u v huv
  apply Prod.ext
  · funext i
    have h := congrFun huv (Fin.castAdd s i)
    simpa [blockTuple] using h
  · funext i
    have h := congrFun huv (Fin.natAdd k i)
    simpa [blockTuple] using h

theorem tuple_frequency_block_tuple {I D : Type*} (f : I → D → ℤ)
    (k s : ℕ) (u : (Fin k → I) × (Fin s → I)) :
    tupleFrequency f (blockTuple k s u) =
      tupleFrequency f u.1 + tupleFrequency f u.2 := by
  simp [tupleFrequency, blockTuple, Fin.sum_univ_add]

theorem power_sum_block_tuple {R : Type*} [CommSemiring R]
    (k s : ℕ) (u : (Fin k → R) × (Fin s → R)) (j : ℕ) :
    powerSum (blockTuple k s u) j = powerSum u.1 j + powerSum u.2 j := by
  simp [powerSum, blockTuple, Fin.sum_univ_add]

/-- After a common residue-class translation, a complete moment
equation gives the graded moduli `p^j` for the first block. -/
theorem powerSums_blocks_modEq {p : ℤ} {k s : ℕ}
    (x y : Fin k → ℤ) (u v : Fin s → ℤ) (a : ℤ)
    (hmom : ∀ j : Fin k,
      powerSum x j.val + powerSum u j.val = powerSum y j.val + powerSum v j.val)
    (hu : ∀ i, u i ≡ a [ZMOD p]) (hv : ∀ i, v i ≡ a [ZMOD p]) :
    ∀ j : Fin k,
      powerSum (fun i => x i - a) j.val ≡ powerSum (fun i => y i - a) j.val
        [ZMOD p ^ (j.val + 1)] := by
  have hfull : ∀ j : Fin k,
      powerSum (blockTuple k s (x, u)) j.val = powerSum (blockTuple k s (y, v)) j.val := by
    intro j
    simpa only [power_sum_block_tuple] using hmom j
  have htrans := powerSums_translate (blockTuple k s (x, u))
    (blockTuple k s (y, v)) (-a) hfull
  intro j
  have heq : powerSum (fun i => x i - a) j.val + powerSum (fun i => u i - a) j.val =
      powerSum (fun i => y i - a) j.val + powerSum (fun i => v i - a) j.val := by
    simpa only [powerSum, blockTuple, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, sub_eq_add_neg] using htrans j
  have hdiv (w : Fin s → ℤ) (hw : ∀ i, w i ≡ a [ZMOD p]) :
      p ^ (j.val + 1) ∣ powerSum (fun i => w i - a) j.val := by
    apply Finset.dvd_sum
    intro i _
    apply pow_dvd_pow_of_dvd
    apply Int.modEq_zero_iff_dvd.mp
    simpa using (hw i).sub_right a
  apply Int.modEq_iff_dvd.mpr
  have hdiff : powerSum (fun i => y i - a) j.val - powerSum (fun i => x i - a) j.val =
      powerSum (fun i => u i - a) j.val - powerSum (fun i => v i - a) j.val := by
    linarith
  rw [hdiff]
  exact dvd_sub (hdiv u hu) (hdiv v hv)

def nonsingularFirstTuple (p k N : ℕ) : Finset (Fin k → Fin N) :=
  Finset.univ.filter fun x => Function.Injective (fun i => ((x i).val + 1 : ZMod p))

theorem first_coordinates_block_tuple (k s N : ℕ)
    (u : (Fin k → Fin N) × (Fin s → Fin N)) :
    firstCoordinates (Nat.le_add_right k s) (blockTuple k s u) =
      fun i => (((u.1 i).val + 1 : ℕ) : ℤ) := by
  funext i
  change (((blockTuple k s u (Fin.castAdd s i)).val + 1 : ℕ) : ℤ) = _
  simp [blockTuple]

theorem modulus_good_tuple_eq_block_image (p k s N : ℕ) :
    modulusGoodTuple p k (k + s) N (Nat.le_add_right k s) =
      ((nonsingularFirstTuple p k N) ×ˢ Finset.univ).image (blockTuple k s) := by
  ext x
  simp only [modulusGoodTuple, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_product, and_true]
  constructor
  · intro hx
    let u : (Fin k → Fin N) × (Fin s → Fin N) :=
      (fun i => x (Fin.castAdd s i), fun i => x (Fin.natAdd k i))
    refine ⟨u, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcast (i : Fin k) : Fin.castLE (Nat.le_add_right k s) i =
          Fin.castAdd s i := Fin.ext rfl
      simpa [firstCoordinates, u, hcast] using hx
    · funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [blockTuple, u]
      · simp [blockTuple, u]
  · rintro ⟨u, hu, rfl⟩
    rw [first_coordinates_block_tuple]
    simpa using (Finset.mem_filter.mp hu).2

theorem modulus_good_moment_energy_eq_product (p k s N : ℕ) :
    momentEnergy k (k + s) N
      (modulusGoodTuple p k (k + s) N (Nat.le_add_right k s)) =
        fiberEnergy
          (productFrequency (tupleFrequency (powerFrequency k N)) (powerFrequency k N) s)
          ((nonsingularFirstTuple p k N) ×ˢ Finset.univ) := by
  unfold momentEnergy
  rw [modulus_good_tuple_eq_block_image]
  have h := fiber_energy_image
    (productFrequency (tupleFrequency (powerFrequency k N)) (powerFrequency k N) s)
    (tupleFrequency (powerFrequency k N)) (blockTuple k s) (block_tuple_injective k s)
    (fun u => tuple_frequency_block_tuple (powerFrequency k N) k s u)
    ((nonsingularFirstTuple p k N) ×ˢ Finset.univ)
  convert h using 1
  congr 1
  ext x
  simp

end LambertDigits.Primes.ShortSums
