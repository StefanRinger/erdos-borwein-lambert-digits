import LambertDigits.Primes.ShortSums.MomentConditioning
import LambertDigits.Primes.ShortSums.TupleCollision

/-!
# The singular branch of classical conditioning

The noninjective first coordinates are covered by at most `k^2` fixed
collisions. Finite Cauchy and the established collision Hölder estimate
give the loss `k^4`.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

def coordinatesPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun ij => ij.1 ≠ ij.2

theorem coordinates_pairs_card_le (k : ℕ) :
    (coordinatesPairs k).card ≤ k ^ 2 := by
  simpa [coordinatesPairs, pow_two] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin k × Fin k)))
      (fun ij => ij.1 ≠ ij.2)

theorem singular_tuple_collision_cover {k b N : ℕ} (hkb : k ≤ b) :
    ∀ x ∈ singularTuple k b N hkb, ∃ ij ∈ coordinatesPairs k,
      x ∈ collisionTuple (Fin N) b
        (Fin.castLE hkb ij.1) (Fin.castLE hkb ij.2) := by
  intro x hx
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp (Finset.mem_filter.mp hx).2
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
  simp only [collisionTuple, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Fin.ext
  dsimp only [firstCoordinates] at heq
  have hnat : (x (Fin.castLE hkb i)).val + 1 =
      (x (Fin.castLE hkb j)).val + 1 := by
    exact_mod_cast heq
  omega

/-- The purely finite part of the singular loss. -/
theorem singular_moment_energy_le_collision {k b N : ℕ}
    (hb : 2 ≤ b) (hkb : k ≤ b) :
    momentEnergy k b N (singularTuple k b N hkb) ≤
      k ^ 4 * collisionEnergy (powerFrequency k N) b := by
  let U : Fin k × Fin k → Finset (Fin b → Fin N) := fun ij =>
    collisionTuple (Fin N) b (Fin.castLE hkb ij.1) (Fin.castLE hkb ij.2)
  have henergy (ij : Fin k × Fin k) (hij : ij ∈ coordinatesPairs k) :
      fiberEnergy (tupleFrequency (powerFrequency k N)) (U ij) =
        collisionEnergy (powerFrequency k N) b := by
    apply fiber_energy_collision _ hb
    intro heq
    exact (Finset.mem_filter.mp hij).2 (Fin.castLE_injective hkb heq)
  have hsum : (∑ ij ∈ coordinatesPairs k,
      fiberEnergy (tupleFrequency (powerFrequency k N)) (U ij)) =
        (coordinatesPairs k).card * collisionEnergy (powerFrequency k N) b := by
    calc
      _ = ∑ _ij ∈ coordinatesPairs k, collisionEnergy (powerFrequency k N) b :=
        Finset.sum_congr rfl henergy
      _ = _ := by simp
  have hbound := fiber_energy_cover_le (tupleFrequency (powerFrequency k N))
    (singularTuple k b N hkb) (coordinatesPairs k) U
    (singular_tuple_collision_cover hkb)
  rw [hsum] at hbound
  calc
    momentEnergy k b N (singularTuple k b N hkb) ≤
        (coordinatesPairs k).card ^ 2 * collisionEnergy (powerFrequency k N) b := by
      simpa only [momentEnergy, pow_two, mul_assoc] using hbound
    _ ≤ (k ^ 2) ^ 2 * collisionEnergy (powerFrequency k N) b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (coordinates_pairs_card_le k) 2)
    _ = _ := by rw [← pow_mul]

/-- Exact singular Hölder loss in the required moment normalization. -/
theorem singular_moment_energy_le {k b N : ℕ} (hb : 2 ≤ b) (hkb : k ≤ b) :
    (momentEnergy k b N (singularTuple k b N hkb) : ℝ) ≤
      (k : ℝ) ^ (4 : ℕ) *
        (vinogradovCount b k N : ℝ) ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) := by
  have hfin : (momentEnergy k b N (singularTuple k b N hkb) : ℝ) ≤
      (k : ℝ) ^ (4 : ℕ) * (collisionEnergy (powerFrequency k N) b : ℝ) := by
    exact_mod_cast singular_moment_energy_le_collision hb hkb
  apply hfin.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [frequency_energy_power_eq] using collision_energy_le (powerFrequency k N) hb

/-- Elementary resolution of the sublinear Hölder branch, including `J=0`. -/
theorem le_pow_of_le_mul_rpow_pred {J A : ℝ} {b : ℕ}
    (hJ : 0 ≤ J) (hA : 0 ≤ A) (hb : 1 ≤ b)
    (h : J ≤ A * J ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ))) :
    J ≤ A ^ b := by
  by_cases hzero : J = 0
  · simp only [hzero]
    positivity
  have hJpos : 0 < J := lt_of_le_of_ne hJ (Ne.symm hzero)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpred : ((b - 1 : ℕ) : ℝ) + 1 = b := by
    exact_mod_cast Nat.sub_add_cancel hb
  have hsum : (b : ℝ)⁻¹ + ((b - 1 : ℕ) : ℝ) / (b : ℝ) = 1 := by
    field_simp
    linarith
  have hfactor : J ^ (b : ℝ)⁻¹ * J ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) = J := by
    rw [← Real.rpow_add hJpos, hsum, Real.rpow_one]
  have hroot : J ^ (b : ℝ)⁻¹ ≤ A := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hJpos
      (((b - 1 : ℕ) : ℝ) / (b : ℝ)))).mp
    calc
      _ = J := by rw [mul_comm, hfactor]
      _ ≤ A * J ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ)) := h
      _ = _ := mul_comm _ _
  simpa only [Real.rpow_natCast] using
    (Real.rpow_inv_le_iff_of_pos hJ hA hbpos).mp hroot

/-- Complete conditioning dichotomy, including the singular branch.
Only the estimate of the nonsingular residue-class moment is not established by this declaration.
-/
theorem moment_conditioning_dichotomy_sharp {k b N : ℕ}
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hkb : k ≤ b)
    (P : Finset ℕ) (hcard : P.card = k ^ 3)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, N < p ^ k) :
    (vinogradovCount b k N : ℝ) ≤ (4 * (k : ℝ) ^ (4 : ℕ)) ^ b ∨
      ∃ p ∈ P, (vinogradovCount b k N : ℝ) ≤
        4 * (k : ℝ) ^ (6 : ℕ) *
          (momentEnergy k b N (modulusGoodTuple p k b N hkb) : ℝ) := by
  have hb : 2 ≤ b := hk.trans hkb
  rcases moment_conditioning_dichotomy (by omega) hN hkb P hcard hprime hlarge with
      hsing | ⟨p, hp, hgood⟩
  · left
    have hs : (vinogradovCount b k N : ℝ) ≤
        4 * (momentEnergy k b N (singularTuple k b N hkb) : ℝ) := by
      exact_mod_cast hsing
    apply le_pow_of_le_mul_rpow_pred (by positivity) (by positivity) (by omega)
    calc
      (vinogradovCount b k N : ℝ) ≤
          4 * (momentEnergy k b N (singularTuple k b N hkb) : ℝ) := hs
      _ ≤ 4 * ((k : ℝ) ^ (4 : ℕ) *
          (vinogradovCount b k N : ℝ) ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ))) :=
        mul_le_mul_of_nonneg_left (singular_moment_energy_le hb hkb) (by norm_num)
      _ = _ := by ring
  · right
    refine ⟨p, hp, ?_⟩
    exact_mod_cast hgood

#print axioms singular_moment_energy_le
#print axioms moment_conditioning_dichotomy_sharp

end LambertDigits.Primes.ShortSums
