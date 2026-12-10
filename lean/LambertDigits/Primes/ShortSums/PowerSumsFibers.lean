import LambertDigits.Primes.ShortSums.PowerSumsNewton
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finite nonsingular moment fibers

Tuples are stored using their canonical representatives `Fin (p^b)`.
Newton reconstruction and unique lifting cover the full moment fiber
by the `k!` permutations of a single tuple.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- Canonical representatives of the same residue class are equal. -/
theorem fin_eq_of_int_modEq {n : ℕ} (x y : Fin n)
    (h : (x.val : ℤ) ≡ y.val [ZMOD (n : ℤ)]) : x = y := by
  apply Fin.ext
  have hx0 : (0 : ℤ) ≤ x.val := by positivity
  have hy0 : (0 : ℤ) ≤ y.val := by positivity
  have hxn : (x.val : ℤ) < n := by exact_mod_cast x.isLt
  have hyn : (y.val : ℤ) < n := by exact_mod_cast y.isLt
  change (x.val : ℤ) % n = (y.val : ℤ) % n at h
  rw [Int.emod_eq_of_lt hx0 hxn, Int.emod_eq_of_lt hy0 hyn] at h
  exact_mod_cast h

/-- For canonical representatives, the modular permutation
representation becomes an actual equality of tuples. -/
theorem exists_perm_of_powerSums_modEq_fin {p k b : ℕ}
    (hp : p.Prime) (hk : k < p) (hb : 1 ≤ b)
    (x y : Fin k → Fin (p ^ b))
    (hx : Function.Injective (fun i => ((x i).val : ZMod p)))
    (hmom : ∀ j : Fin k,
      powerSum (fun i => ((x i).val : ℤ)) j.val ≡
        powerSum (fun i => ((y i).val : ℤ)) j.val [ZMOD (p : ℤ) ^ b]) :
    ∃ σ : Equiv.Perm (Fin k), y = fun i => x (σ i) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_powerSums_modEq hp hk hb
    (fun i => ((x i).val : ℤ)) (fun i => ((y i).val : ℤ)) (by simpa using hx) hmom
  refine ⟨σ, funext fun i => fin_eq_of_int_modEq (y i) (x (σ i)) ?_⟩
  simpa only [Nat.cast_pow] using hσ i

/-- A nonsingular full moment fiber modulo `p^b`. -/
def nonsingularMomentFiber (p k b : ℕ) (c : Fin k → ℤ) :
    Finset (Fin k → Fin (p ^ b)) :=
  Finset.univ.filter fun x =>
    Function.Injective (fun i => ((x i).val : ZMod p)) ∧
      ∀ j : Fin k, powerSum (fun i => ((x i).val : ℤ)) j.val ≡
        c j [ZMOD (p : ℤ) ^ b]

/-- Every full nonsingular moment fiber has at most `k!` elements. -/
theorem nonsingularMomentFiber_card_le {p k b : ℕ}
    (hp : p.Prime) (hk : k < p) (hb : 1 ≤ b) (c : Fin k → ℤ) :
    (nonsingularMomentFiber p k b c).card ≤ k.factorial := by
  classical
  by_cases hempty : nonsingularMomentFiber p k b c = ∅
  · simp [hempty]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hx' := (Finset.mem_filter.mp hx).2
  let orbit : Finset (Fin k → Fin (p ^ b)) :=
    Finset.univ.image fun σ : Equiv.Perm (Fin k) => fun i => x (σ i)
  have hsub : nonsingularMomentFiber p k b c ⊆ orbit := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨σ, hσ⟩ := exists_perm_of_powerSums_modEq_fin hp hk hb x y hx'.1
      (fun j => (hx'.2 j).trans (hy'.2 j).symm)
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ.symm⟩
  calc
    (nonsingularMomentFiber p k b c).card ≤ orbit.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
    _ = k.factorial := by simp [Fintype.card_perm]

/-- Representatives modulo `p^b` belonging to a specified class
modulo `p^a`. The target class may be given by any integer. -/
def primePowerResidueFiber (p b a : ℕ) (c : ℤ) : Finset (Fin (p ^ b)) :=
  Finset.univ.filter fun x => (x.val : ℤ) ≡ c [ZMOD (p : ℤ) ^ a]

/-- A class modulo `p^a` has at most `p^(b-a)` representatives
modulo `p^b`. The proof injects the representatives into the upper digit
block through integer division. -/
theorem primePowerResidueFiber_card_le {p b a : ℕ}
    (hp : 0 < p) (hab : a ≤ b) (c : ℤ) :
    (primePowerResidueFiber p b a c).card ≤ p ^ (b - a) := by
  classical
  apply (Finset.card_le_card_of_injOn (fun x : Fin (p ^ b) => x.val / p ^ a)
    (s := primePowerResidueFiber p b a c)
    (t := Finset.range (p ^ (b - a))) ?_ ?_).trans_eq (Finset.card_range _)
  · intro x _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp a)).mpr
    calc
      x.val < p ^ b := x.isLt
      _ = p ^ (b - a) * p ^ a := by rw [← pow_add, Nat.sub_add_cancel hab]
  · intro x hx y hy hdiv
    have hmod : (x.val : ℤ) ≡ y.val [ZMOD (p : ℤ) ^ a] :=
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hnat : x.val % p ^ a = y.val % p ^ a :=
      Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_pow] using hmod)
    apply Fin.ext
    have hxd := Nat.mod_add_div x.val (p ^ a)
    have hyd := Nat.mod_add_div y.val (p ^ a)
    dsimp only at hdiv
    rw [hdiv, hnat] at hxd
    omega

/-- The first `k` moments, each as a canonical residue modulo `p^b`. -/
def fullMomentVector (p k b : ℕ) (hp : 0 < p)
    (x : Fin k → Fin (p ^ b)) : Fin k → Fin (p ^ b) :=
  fun j => ⟨powerSum (fun i => (x i).val) j.val % p ^ b,
    Nat.mod_lt _ (pow_pos hp b)⟩

theorem powerSum_modEq_fullMomentVector (p k b : ℕ) (hp : 0 < p)
    (x : Fin k → Fin (p ^ b)) (j : Fin k) :
    powerSum (fun i => ((x i).val : ℤ)) j.val ≡
      ((fullMomentVector p k b hp x j).val : ℤ) [ZMOD (p : ℤ) ^ b] := by
  have hn : powerSum (fun i => (x i).val) j.val ≡
      (fullMomentVector p k b hp x j).val [MOD p ^ b] := by
    simp [Nat.ModEq, fullMomentVector]
  have hz := Int.natCast_modEq_iff.mpr hn
  simpa only [powerSum, Nat.cast_sum, Nat.cast_pow] using hz

/-- The mixed moment conditions of the classical Vinogradov method:
moment `j+1` is specified only modulo `p^(j+1)`, while the coordinates
are counted modulo `p^k`. -/
def nonsingularMixedMomentFiber (p k : ℕ) (c : Fin k → ℤ) :
    Finset (Fin k → Fin (p ^ k)) :=
  Finset.univ.filter fun x =>
    Function.Injective (fun i => ((x i).val : ZMod p)) ∧
      ∀ j : Fin k, powerSum (fun i => ((x i).val : ℤ)) j.val ≡
        c j [ZMOD (p : ℤ) ^ (j.val + 1)]

/-- The number of possible full moment vectors satisfying the
mixed specifications is at most `p^(k(k-1)/2)`. -/
theorem mixedMomentTargets_card_le {p k : ℕ} (hp : 0 < p) (c : Fin k → ℤ) :
    (Fintype.piFinset fun j : Fin k =>
      primePowerResidueFiber p k (j.val + 1) (c j)).card ≤ p ^ (k * (k - 1) / 2) := by
  classical
  rw [Fintype.card_piFinset]
  calc
    (∏ j : Fin k, (primePowerResidueFiber p k (j.val + 1) (c j)).card) ≤
        ∏ j : Fin k, p ^ (k - (j.val + 1)) := by
      apply Finset.prod_le_prod'
      intro j _
      exact primePowerResidueFiber_card_le hp (Nat.succ_le_of_lt j.isLt) (c j)
    _ = p ^ (∑ j : Fin k, (k - (j.val + 1))) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ = p ^ (k * (k - 1) / 2) := by
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => k - (j + 1)) k]
      have heq : (fun j : ℕ => k - (j + 1)) = fun j => k - 1 - j := by
        funext j
        omega
      rw [heq, Finset.sum_range_reflect (fun j : ℕ => j) k, Finset.sum_range_id]

/-- **Nonsingular mixed congruence counting.**
For `p > k`, a mixed moment fiber contains at most `k! p^(k(k-1)/2)`
ordered tuples modulo `p^k` with distinct residues modulo `p`. -/
theorem nonsingularMixedMomentFiber_card_le {p k : ℕ}
    (hp : p.Prime) (hk : k < p) (c : Fin k → ℤ) :
    (nonsingularMixedMomentFiber p k c).card ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
  classical
  by_cases hk0 : k = 0
  · subst k
    have h := Finset.card_le_one_of_subsingleton (s := nonsingularMixedMomentFiber p 0 c)
    simpa using h
  have hk1 : 1 ≤ k := by omega
  let s := nonsingularMixedMomentFiber p k c
  let t := Fintype.piFinset fun j : Fin k =>
    primePowerResidueFiber p k (j.val + 1) (c j)
  let f := fullMomentVector p k k hp.pos
  have hmaps : (s : Set (Fin k → Fin (p ^ k))).MapsTo f t := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hm := (Finset.mem_filter.mp hx).2.2 j
    have hv := (powerSum_modEq_fullMomentVector p k k hp.pos x j).symm.of_dvd
      (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt j.isLt))
    exact hv.trans hm
  have hcards (v : Fin k → Fin (p ^ k)) : (s.filter fun x => f x = v).card ≤ k.factorial := by
    have hsub : (s.filter fun x => f x = v) ⊆
        nonsingularMomentFiber p k k (fun j => ((v j).val : ℤ)) := by
      intro x hx
      obtain ⟨hxs, hxv⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxs).2.1, ?_⟩
      intro j
      have hm := powerSum_modEq_fullMomentVector p k k hp.pos x j
      change powerSum (fun i => ((x i).val : ℤ)) j.val ≡
        ((f x j).val : ℤ) [ZMOD (p : ℤ) ^ k] at hm
      simpa only [hxv] using hm
    exact (Finset.card_le_card hsub).trans (nonsingularMomentFiber_card_le hp hk hk1 _)
  calc
    s.card = ∑ v ∈ t, (s.filter fun x => f x = v).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _v ∈ t, k.factorial := Finset.sum_le_sum fun v _ => hcards v
    _ = k.factorial * t.card := by simp [Nat.mul_comm]
    _ ≤ k.factorial * p ^ (k * (k - 1) / 2) :=
      Nat.mul_le_mul_left _ (mixedMomentTargets_card_le hp.pos c)

end LambertDigits.Primes.ShortSums
