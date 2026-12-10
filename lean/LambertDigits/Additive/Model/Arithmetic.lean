import LambertDigits.Additive.Model.Definitions

/-! # Lemma: additive truncation

The representation of additive functions by their prime-power values
and the global Omega bound are taken from the existing integer-valued
interface through a cast adapter.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

theorem additive.cast_int {w : ℕ → ℕ} (hw : additive w) :
    LambertDigits.Averages.IsArithmeticAdditive (fun n => (w n : ℤ)) := by
  intro m n hm hn hmn
  change (w (m * n) : ℤ) = (w m : ℤ) + (w n : ℤ)
  exact_mod_cast hw hm hn hmn

theorem additive.map_one {w : ℕ → ℕ} (hw : additive w) : w 1 = 0 := by
  have h := LambertDigits.Averages.IsArithmeticAdditive.map_one
    (f := fun n => (w n : ℤ)) (additive.cast_int hw)
  change (w 1 : ℤ) = 0 at h
  exact_mod_cast h

/-- The existing integer-valued decomposition theorem, for natural-number values. -/
theorem additive.eq_sum_primePowers {w : ℕ → ℕ} (hw : additive w)
    {n : ℕ} (hn : n ≠ 0) :
    w n = ∑ p ∈ n.primeFactors, w (p ^ n.factorization p) := by
  have h := LambertDigits.Averages.IsArithmeticAdditive.eq_sum_primePowers
    (f := fun n => (w n : ℤ)) (additive.cast_int hw) hn
  change (w n : ℤ) = ∑ p ∈ n.primeFactors, (w (p ^ n.factorization p) : ℤ) at h
  exact_mod_cast h

theorem truncation_eq_sum (w : ℕ → ℕ) (P k n : ℕ) :
    truncation w P k n =
      ∑ p ∈ n.primeFactors,
        if p ≤ P then w (p ^ min (n.factorization p) k) else 1 := rfl

@[simp] theorem truncation_zero (w : ℕ → ℕ) (P k : ℕ) :
    truncation w P k 0 = 0 := by
  simp [truncation]

@[simp] theorem truncation_one (w : ℕ → ℕ) (P k : ℕ) :
    truncation w P k 1 = 0 := by
  simp [truncation]

/-- Arbitrary local prime-power values define an additive truncation. -/
theorem truncation_additive (w : ℕ → ℕ) (P k : ℕ) :
    additive (truncation w P k) := by
  intro m n _ _ hmn
  unfold truncation
  rw [Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.sum_add_index_of_disjoint
    (show Disjoint m.factorization.support n.factorization.support from
      hmn.disjoint_primeFactors) _

/-- The values prescribed in the paper at every positive prime power. -/
theorem truncation_prime_pow (w : ℕ → ℕ) (P k : ℕ)
    {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    truncation w P k (p ^ v) =
      if p ≤ P then w (p ^ min v k) else 1 := by
  simp only [truncation, Finsupp.sum, Nat.support_factorization,
    Nat.primeFactors_prime_pow (by omega : v ≠ 0) hp,
    sum_singleton, Nat.factorization_pow_self hp]

theorem truncation_prime {w : ℕ → ℕ} (hw : Class w)
    (P : ℕ) {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    truncation w P k p = 1 := by
  have h := truncation_prime_pow w P k hp (v := 1) le_rfl
  simpa only [pow_one, Nat.min_eq_left hk, hw.prime p hp, ite_self] using h

theorem truncation_class {w : ℕ → ℕ} (hw : Class w)
    (P : ℕ) {k : ℕ} (hk : 1 ≤ k) : Class (truncation w P k) :=
  ⟨truncation_additive w P k, fun _ hp => truncation_prime hw P hk hp⟩

theorem one_le_intersection_constant (w : ℕ → ℕ) (P k : ℕ) :
    1 ≤ intersectionConstant w P k := le_max_left _ _

/-- The stronger constant bound in the lemma, before linear tameness. -/
theorem truncation_prime_pow_le (w : ℕ → ℕ) (P k : ℕ)
    {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) :
    truncation w P k (p ^ v) ≤ intersectionConstant w P k := by
  rw [truncation_prime_pow w P k hp hv]
  unfold intersectionConstant
  split_ifs with hpP
  · have hmem : (p, min v k) ∈ P.primesLE ×ˢ range (k + 1) := by
      exact mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpP, hp⟩,
        mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right v k))⟩
    exact (Finset.le_sup (f := fun pj : ℕ × ℕ => w (pj.1 ^ pj.2)) hmem).trans
      (le_max_right _ _)
  · exact le_max_left _ _

theorem truncation_tame (w : ℕ → ℕ) (P k : ℕ) :
    tame (truncation w P k) := by
  refine ⟨intersectionConstant w P k, one_le_intersection_constant w P k, ?_⟩
  intro p v hp hv
  exact (truncation_prime_pow_le w P k hp hv).trans
    (by simpa using Nat.mul_le_mul_left (intersectionConstant w P k) hv)

/-- At every positive source outside the wild set, all local
prime-power values are preserved. -/
theorem truncation_eq_of_not_wild {w : ℕ → ℕ} (hw : Class w)
    (P k : ℕ) {n : ℕ} (hn : n ≠ 0) (hgood : ¬ Wild P k n) :
    w n = truncation w P k n := by
  calc
    w n = ∑ p ∈ n.primeFactors, w (p ^ n.factorization p) :=
      additive.eq_sum_primePowers hw.additive hn
    _ = truncation w P k n := by
      rw [truncation_eq_sum]
      apply sum_congr rfl
      intro p hpn
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      by_cases hpP : p ≤ P
      · have hval : n.factorization p ≤ k := by
          by_contra hnot
          have hpow : p ^ (k + 1) ∣ n :=
            (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)
          exact hgood (Or.inr ⟨p, Nat.mem_primesLE.mpr ⟨hpP, hp⟩, hpow⟩)
        simp only [hpP, ↓reduceIte, Nat.min_eq_left hval]
      · have hpos : 0 < n.factorization p :=
          hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
        have hsmall : n.factorization p < 2 := by
          by_contra hnot
          have hpow : p ^ 2 ∣ n :=
            (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)
          exact hgood (Or.inl ⟨p, hp, Nat.lt_of_not_ge hpP, hpow⟩)
        have hval : n.factorization p = 1 := by omega
        simp only [hpP, ↓reduceIte, hval, pow_one, hw.prime p hp]

/-- The global C-Omega bound is a cast of the already established theorem. -/
theorem additive.le_mul_cardFactors {w : ℕ → ℕ} (hw : additive w) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ C * v)
    {n : ℕ} (hn : n ≠ 0) :
    w n ≤ C * ArithmeticFunction.cardFactors n := by
  have hbound : LambertDigits.Averages.PrimePowerBound
      (fun n => (w n : ℤ)) (C : ℝ) := by
    intro p v hp hv
    change |((w (p ^ v) : ℤ) : ℝ)| ≤ (C : ℝ) * (v : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (w (p ^ v)))]
    exact_mod_cast hC p v hp hv
  have h := LambertDigits.Averages.IsArithmeticAdditive.abs_le_mul_cardFactors
    (additive.cast_int hw) hbound hn
  change |((w n : ℤ) : ℝ)| ≤ (C : ℝ) * ArithmeticFunction.cardFactors n at h
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (w n))] at h
  exact_mod_cast h

theorem tame.exists_le_mul_cardFactors {w : ℕ → ℕ} (hz : tame w)
    (hw : additive w) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      w n ≤ C * ArithmeticFunction.cardFactors n := by
  obtain ⟨C, hC, hlocal⟩ := hz
  exact ⟨C, hC, fun _ hn => additive.le_mul_cardFactors hw hlocal hn⟩

theorem omega_class : Class LambertDigits.Arithmetic.Model.omega := by
  constructor
  · intro m n _ _ hmn
    exact ArithmeticFunction.cardDistinctFactors_mul hmn
  · intro p hp
    exact ArithmeticFunction.cardDistinctFactors_apply_prime hp

theorem omega_tame : tame LambertDigits.Arithmetic.Model.omega := by
  refine ⟨1, le_rfl, ?_⟩
  intro p v hp hv
  simpa only [LambertDigits.Arithmetic.Model.omega,
    ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (by omega : v ≠ 0),
    one_mul] using hv

/-- For omega, no admissible truncation changes even a single value. -/
theorem truncation_omega (P : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    truncation LambertDigits.Arithmetic.Model.omega P k = LambertDigits.Arithmetic.Model.omega := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [LambertDigits.Arithmetic.Model.omega]
  · rw [truncation_eq_sum, additive.eq_sum_primePowers omega_class.additive hn]
    apply sum_congr rfl
    intro p hpn
    have hp := Nat.prime_of_mem_primeFactors hpn
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn)
    have hfull : LambertDigits.Arithmetic.Model.omega (p ^ n.factorization p) = 1 :=
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (by omega)
    have hcut : LambertDigits.Arithmetic.Model.omega (p ^ min (n.factorization p) k) = 1 :=
      ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (by omega)
    simp only [hfull, hcut, ite_self]

#print axioms truncation_class
#print axioms truncation_prime_pow_le
#print axioms truncation_tame
#print axioms truncation_eq_of_not_wild
#print axioms additive.le_mul_cardFactors
#print axioms truncation_omega

end LambertDigits.Additive.Model
