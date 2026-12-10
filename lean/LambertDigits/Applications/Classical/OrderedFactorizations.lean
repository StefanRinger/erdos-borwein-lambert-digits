import LambertDigits.Applications.Classical.OrderedFactorizationsDefinitions
import LambertDigits.Resonance.ZeroBlocks.Definitions
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The actual generalized divisor function belongs to `M_k`

An explicit bijection first decomposes the counting function into a divisor
sum. This then gives the identity with the k-th Dirichlet convolution of
zeta, multiplicativity, and the local binomial formula. In particular, no
Euler formula is a hypothesis of this module.
-/

noncomputable section
open Finset
open scoped BigOperators ArithmeticFunction.zeta

namespace LambertDigits.Applications.Classical

theorem OrderedFactorizations.factor_le {k n : ℕ}
    (v : OrderedFactorizations k n) (i : Fin k) : v.1 i ≤ n := by
  exact (Finset.single_le_prod' (fun j _ => v.2.1 j)
    (Finset.mem_univ i)).trans_eq v.2.2

/-- The counted type is genuinely finite, including both zero indices. -/
instance orderedFactorizations_finite (k n : ℕ) :
    Finite (OrderedFactorizations k n) := by
  let f : OrderedFactorizations k n → (Fin k → Fin (n + 1)) :=
    fun v i => ⟨v.1 i, Nat.lt_succ_of_le (v.factor_le i)⟩
  apply Finite.of_injective f
  intro v w h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

theorem orderedDivisorCount_at_zero (k : ℕ) : orderedDivisorCount k 0 = 0 := by
  letI : IsEmpty (OrderedFactorizations k 0) := ⟨fun v => by
    have hpos : 0 < ∏ i, v.1 i := Finset.prod_pos (fun i _ => v.2.1 i)
    rw [v.2.2] at hpos
    exact Nat.lt_irrefl 0 hpos⟩
  exact Nat.card_of_isEmpty

theorem orderedDivisorCount_zero_factors (n : ℕ) :
    orderedDivisorCount 0 n = if n = 1 then 1 else 0 := by
  classical
  by_cases hn : n = 1
  · subst n
    letI : Nonempty (OrderedFactorizations 0 1) :=
      ⟨⟨Fin.elim0, ⟨fun i => Fin.elim0 i, by simp⟩⟩⟩
    letI : Subsingleton (OrderedFactorizations 0 1) :=
      ⟨fun v w => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simp only [orderedDivisorCount]
    exact Nat.card_unique
  · letI : IsEmpty (OrderedFactorizations 0 n) := ⟨fun v => by
      apply hn
      simpa using v.2.2.symm⟩
    simp only [orderedDivisorCount, if_neg hn, Nat.card_of_isEmpty]

/-- Delete the first factor; the product of the remaining factors is a divisor. -/
def orderedFactorizations_succ_equiv (k n : ℕ) (hn : n ≠ 0) :
    OrderedFactorizations (k + 1) n ≃
      Σ d : {d : ℕ // d ∈ n.divisors}, OrderedFactorizations k d.1 where
  toFun v := by
    let w : Fin k → ℕ := fun i => v.1 i.succ
    have hd : (∏ i, w i) ∣ n := by
      refine ⟨v.1 0, ?_⟩
      exact v.2.2.symm.trans ((Fin.prod_univ_succ v.1).trans (mul_comm _ _))
    exact ⟨⟨∏ i, w i, Nat.mem_divisors.mpr ⟨hd, hn⟩⟩,
      ⟨w, ⟨fun i => v.2.1 i.succ, rfl⟩⟩⟩
  invFun u := by
    have hdpos : 0 < u.1.1 := Nat.pos_of_mem_divisors u.1.2
    have hdvd : u.1.1 ∣ n := Nat.dvd_of_mem_divisors u.1.2
    have hdle : u.1.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    refine ⟨Fin.cons (n / u.1.1) u.2.1, ⟨?_, ?_⟩⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.div_pos hdle hdpos
      · simpa using u.2.2.1 j
    · simpa only [Fin.prod_cons, u.2.2.2] using Nat.div_mul_cancel hdvd
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change n / (∏ j : Fin k, v.1 j.succ) = v.1 0
      calc
        _ = (v.1 0 * ∏ j : Fin k, v.1 j.succ) /
            (∏ j : Fin k, v.1 j.succ) := congrArg
              (fun t => t / (∏ j : Fin k, v.1 j.succ))
              (v.2.2.symm.trans (Fin.prod_univ_succ v.1))
        _ = _ := Nat.mul_div_cancel _ (Finset.prod_pos (fun j _ => v.2.1 j.succ))
    · rfl
  right_inv u := by
    rcases u with ⟨⟨d, hd⟩, ⟨w, hw, hprod⟩⟩
    change (∏ i, w i) = d at hprod
    subst d
    rfl

/-- The exact divisor-sum recurrence, proved from the counted tuples. -/
theorem orderedDivisorCount_succ (k n : ℕ) :
    orderedDivisorCount (k + 1) n = ∑ d ∈ n.divisors, orderedDivisorCount k d := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [orderedDivisorCount_at_zero]
  · rw [orderedDivisorCount, Nat.card_congr (orderedFactorizations_succ_equiv k n hn),
      Nat.card_sigma]
    change (∑ d : {d : ℕ // d ∈ n.divisors}, orderedDivisorCount k d.1) = _
    exact Finset.sum_coe_sort n.divisors (orderedDivisorCount k)

/-- The literal factorization count is the k-fold Dirichlet convolution of zeta. -/
theorem orderedDivisorCount_eq_zeta_pow (k n : ℕ) :
    orderedDivisorCount k n = (ArithmeticFunction.zeta ^ k) n := by
  induction k generalizing n with
  | zero => simp [orderedDivisorCount_zero_factors, ArithmeticFunction.one_apply]
  | succ k ih =>
    rw [orderedDivisorCount_succ, pow_succ, ArithmeticFunction.mul_zeta_apply]
    exact Finset.sum_congr rfl (fun d _ => ih d)

/-- Local prime-power values, derived by summing the divisor recurrence. -/
theorem zeta_pow_prime_power (k p v : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.zeta ^ (k + 1)) (p ^ v) = (k + 1).multichoose v := by
  induction k generalizing v with
  | zero => simp [ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ,
      ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    have heq : k + 1 + 1 + v - 1 = v + (k + 1) := by omega
    rw [heq]
    exact Nat.choose_symm_of_eq_add (by omega)

theorem orderedDivisorCount_prime_power {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (v : ℕ) :
    orderedDivisorCount k (p ^ v) = k.multichoose v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [orderedDivisorCount_eq_zeta_pow]
  exact zeta_pow_prime_power j p v hp

/-- The binomial coefficient in the paper, now attached to the literal count. -/
theorem orderedDivisorCount_prime_power_choose {k p : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (v : ℕ) :
    orderedDivisorCount k (p ^ v) = (v + k - 1).choose (k - 1) := by
  rw [orderedDivisorCount_prime_power hk hp, Nat.multichoose_eq]
  have heq : k + v - 1 = v + (k - 1) := by omega
  have heq' : v + k - 1 = v + (k - 1) := by omega
  rw [heq, heq']
  exact Nat.choose_symm_of_eq_add rfl

theorem orderedDivisorCount_factorization {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    orderedDivisorCount k n =
      ∏ p ∈ n.factorization.support, k.multichoose (n.factorization p) := by
  rw [orderedDivisorCount_eq_zeta_pow,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (ArithmeticFunction.zeta ^ k) ArithmeticFunction.isMultiplicative_zeta.pow (Nat.ne_of_gt hn)]
  change (∏ p ∈ n.factorization.support,
    (ArithmeticFunction.zeta ^ k) (p ^ n.factorization p)) = _
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rw [← orderedDivisorCount_eq_zeta_pow, orderedDivisorCount_prime_power hk hprime]

theorem orderedDivisor_multichoose_le {k : ℕ} (hk : 1 ≤ k) (v : ℕ) :
    k.multichoose v ≤ k ^ v := by
  rw [Nat.multichoose_eq]
  have heq : k + v - 1 = (k - 1) + v := by omega
  rw [heq]
  simpa only [Nat.sub_add_cancel hk] using Nat.choose_add_le_add_one_pow (k - 1) v

/-- Fully proved local data; the growth constant can be chosen to be `k`. -/
def orderedDivisorData (k : ℕ) (hk : 2 ≤ k) : LambertDigits.Resonance.ZeroBlocks.MData k where
  two_le_a := hk
  G := k.multichoose
  G_zero := Nat.multichoose_zero_right k
  G_one := Nat.multichoose_one_right k
  K := k
  two_le_K := by exact_mod_cast hk
  growth := by
    intro v
    exact_mod_cast orderedDivisor_multichoose_le (by omega : 1 ≤ k) v

/-- Corollary: the actual ordered factorization coefficients lie in `M_k`.
-/
theorem orderedDivisorCoefficients_isM {k : ℕ} (hk : 2 ≤ k) :
    LambertDigits.Resonance.ZeroBlocks.IsM k (orderedDivisorCoefficients k) := by
  refine ⟨orderedDivisorData k hk, fun n hn => ?_⟩
  simp only [orderedDivisorCoefficients, LambertDigits.Resonance.ZeroBlocks.MData.coeff, orderedDivisorData]
  rw [orderedDivisorCount_factorization (by omega : 1 ≤ k) hn, Nat.cast_prod]

/-- The application uses exactly the series printed in the paper. -/
theorem seriesValue_orderedDivisorCoefficients (k B : ℕ) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B (orderedDivisorCoefficients k) =
      ∑' n : ℕ+, (orderedDivisorCount k (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ) := by
  simp only [LambertDigits.Resonance.ZeroBlocks.seriesValue, orderedDivisorCoefficients, Int.cast_natCast]

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.orderedDivisorCoefficients_isM
#print axioms LambertDigits.Applications.Classical.orderedDivisorCount_prime_power_choose
#print axioms LambertDigits.Applications.Classical.seriesValue_orderedDivisorCoefficients
