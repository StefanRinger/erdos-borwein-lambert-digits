import LambertDigits.Primes.ShortSums.BlockTuple
import LambertDigits.Primes.ShortSums.ProductEnergyComparison

/-!
# Nonsingular conditioning on a common residue class

Weighted Hölder, mixed congruence counting, and the inhomogeneous energy
comparison are assembled without an additional analytic contract.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.ShortSums

attribute [local irreducible] fiberEnergy

set_option maxHeartbeats 100000 in
theorem exists_modulus_good_moment_energy_residue_class {p k s N : ℕ}
    (hp : 0 < p) (hs : 1 ≤ s) :
    ∃ a : ZMod p,
      (momentEnergy k (k + s) N
        (modulusGoodTuple p k (k + s) N (Nat.le_add_right k s)) : ℝ) ≤
        (p : ℝ) ^ (2 * s) *
          (fiberEnergy
            (productFrequency (tupleFrequency (powerFrequency k N)) (powerFrequency k N) s)
            ((nonsingularFirstTuple p k N) ×ˢ residueClassesTuple p N s a) : ℝ) := by
  rcases p with _ | p
  · omega
  obtain ⟨a, ha⟩ := exists_product_energy_partition_bound
    (I := Fin k → Fin N) (J := Fin N) (R := ZMod (p + 1)) (D := Fin k) (s := s)
    (tupleFrequency (powerFrequency k N)) (powerFrequency k N)
    (nonsingularFirstTuple (p + 1) k N)
    (fun n : Fin N => ((n.val + 1 : ℕ) : ZMod (p + 1))) hs
  refine ⟨a, ?_⟩
  rw [modulus_good_moment_energy_eq_product]
  simp only [ZMod.card] at ha
  convert ha using 1
  congr 3
  ext x
  simp [residueClassesTuple]

/-- Equality of the full moment vectors forces the exact support
condition of the already established mixed interval fiber. -/
theorem residue_classes_product_support {p k s N : ℕ} (hp : 0 < p)
    (a : ZMod p) (x y : Fin k → Fin N) (u v : Fin s → Fin N)
    (hx : x ∈ nonsingularFirstTuple p k N)
    (hu : u ∈ residueClassesTuple p N s a) (hv : v ∈ residueClassesTuple p N s a)
    (heq : tupleFrequency (powerFrequency k N) x +
        tupleFrequency (powerFrequency k N) u =
      tupleFrequency (powerFrequency k N) y + tupleFrequency (powerFrequency k N) v) :
    (x, y) ∈ intervalMixedMomentPairs p k N (a.val : ℤ) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hres (w : Fin s → Fin N) (hw : w ∈ residueClassesTuple p N s a) (i : Fin s) :
      ((w i).val : ℤ) + 1 ≡ (a.val : ℤ) [ZMOD (p : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simpa using (Finset.mem_filter.mp hw).2 i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, ?_⟩
  apply powerSums_blocks_modEq
    (fun i => ((x i).val : ℤ) + 1) (fun i => ((y i).val : ℤ) + 1)
    (fun i => ((u i).val : ℤ) + 1) (fun i => ((v i).val : ℤ) + 1) (a.val : ℤ)
  · intro j
    have h := congrFun heq j
    simpa only [tupleFrequency, powerFrequency, Finset.sum_apply, Pi.add_apply,
      powerSum, Nat.cast_add, Nat.cast_one] using h
  · exact hres u hu
  · exact hres v hv

/-- The full count for a fixed residue class, including all
nonsingular first tuples. -/
theorem residue_classes_product_energy_le {p k s N : ℕ}
    (hp : p.Prime) (hk : k < p) (hN : N ≤ p ^ k) (a : ZMod p) :
    fiberEnergy
      (productFrequency (tupleFrequency (powerFrequency k N)) (powerFrequency k N) s)
      ((nonsingularFirstTuple p k N) ×ˢ residueClassesTuple p N s a) ≤
        N ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) *
          vinogradovCount s k (N / p + 1) := by
  have h := product_energy_le_support_card_mul
    (tupleFrequency (powerFrequency k N)) (tupleFrequency (powerFrequency k N))
    (nonsingularFirstTuple p k N) (residueClassesTuple p N s a)
    (intervalMixedMomentPairs p k N (a.val : ℤ))
    (fun x hx y _ u hu v hv heq => residue_classes_product_support hp.pos a x y u v hx hu hv heq)
  exact h.trans (Nat.mul_le_mul
    (intervalMixedMomentPairs_card_le hp hk hN (a.val : ℤ)) (residue_classes_energy_le hp.pos a))

/-- Complete nonsingular recursion step with the exact prime
factor `p^(2s+k(k−1)/2)`. -/
theorem modulus_good_moment_energy_le {p k s N : ℕ}
    (hp : p.Prime) (hk : k < p) (hN : N ≤ p ^ k) (hs : 1 ≤ s) :
    (momentEnergy k (k + s) N
      (modulusGoodTuple p k (k + s) N (Nat.le_add_right k s)) : ℝ) ≤
        (k.factorial : ℝ) * (N : ℝ) ^ k *
          (p : ℝ) ^ (2 * s + k * (k - 1) / 2) *
            (vinogradovCount s k (N / p + 1) : ℝ) := by
  obtain ⟨a, ha⟩ := exists_modulus_good_moment_energy_residue_class
    (k := k) (s := s) (N := N) hp.pos hs
  have hcount :
      (fiberEnergy
        (productFrequency (tupleFrequency (powerFrequency k N)) (powerFrequency k N) s)
        ((nonsingularFirstTuple p k N) ×ˢ residueClassesTuple p N s a) : ℝ) ≤
      (N : ℝ) ^ k * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) *
        (vinogradovCount s k (N / p + 1) : ℝ) := by
    exact_mod_cast residue_classes_product_energy_le (s := s) hp hk hN a
  apply ha.trans
  calc
    _ ≤ (p : ℝ) ^ (2 * s) *
        ((N : ℝ) ^ k * ((k.factorial : ℝ) * (p : ℝ) ^ (k * (k - 1) / 2)) *
          (vinogradovCount s k (N / p + 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by rw [pow_add]; ring

#print axioms residue_classes_product_support
#print axioms modulus_good_moment_energy_le

end LambertDigits.Primes.ShortSums
