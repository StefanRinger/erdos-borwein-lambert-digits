import LambertDigits.Applications.Classical.IdealsDefinitions
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Actual norm counting and its Dirichlet convolution

Multiplicativity is proved on the actual finite norm fibers. For coprime
positive norms `m,n`, the inverse of the ideal-product map is
`H ↦ (H ⊔ (m), H ⊔ (n))`.
-/

noncomputable section
open Finset
open scoped BigOperators NumberField Classical
universe u

namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

instance idealNormFiber_finite (n : ℕ) : Finite (IdealNormFiber K n) := by
  letI : Finite {J : Ideal (𝓞 K) // J.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  apply Finite.of_injective
    (fun I : IdealNormFiber K n => (⟨I.1.1, I.2⟩ : {J : Ideal (𝓞 K) // J.absNorm = n}))
  intro I J h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun A : {J : Ideal (𝓞 K) // J.absNorm = n} => A.1) h

@[simp] theorem idealNormCount_zero : idealNormCount K 0 = 0 := by
  letI : IsEmpty (IdealNormFiber K 0) := ⟨fun I =>
    I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
  exact Nat.card_of_isEmpty

@[simp] theorem idealNormCount_one : idealNormCount K 1 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⟨⊤, top_ne_bot⟩, Ideal.absNorm_top⟩, ?_⟩
  intro I
  apply Subtype.ext
  apply Subtype.ext
  exact Ideal.absNorm_eq_one_iff.mp I.2

private theorem natCast_ideal_coprime {m n : ℕ} (hmn : m.Coprime n) :
    Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ :=
  Ideal.isCoprime_iff_sup_eq.mp
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr hmn.cast)

private theorem norm_split_product (H : Ideal (𝓞 K)) {m n : ℕ}
    (hH : H.absNorm = m * n) (hmn : m.Coprime n) :
    (H ⊔ Ideal.span {(m : 𝓞 K)}) * (H ⊔ Ideal.span {(n : 𝓞 K)}) = H := by
  have hmnspan : Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} ≤ H := by
    rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hH]
    exact Ideal.span_singleton_absNorm_le H
  have hcop : (H ⊔ Ideal.span {(m : 𝓞 K)}) ⊔
      (H ⊔ Ideal.span {(n : 𝓞 K)}) = ⊤ := by
    apply le_antisymm le_top
    calc
      ⊤ = Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} :=
        (natCast_ideal_coprime K hmn).symm
      _ ≤ (H ⊔ Ideal.span {(m : 𝓞 K)}) ⊔
          (H ⊔ Ideal.span {(n : 𝓞 K)}) := sup_le_sup le_sup_right le_sup_right
  apply le_antisymm
  · rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
      (sup_le Ideal.mul_le_left hmnspan)
  · rw [Ideal.mul_eq_inf_of_coprime hcop]
    exact le_inf le_sup_left le_sup_left

private theorem norm_split_norms (H : Ideal (𝓞 K)) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hH : H.absNorm = m * n) (hmn : m.Coprime n) :
    (H ⊔ Ideal.span {(m : 𝓞 K)}).absNorm = m ∧
      (H ⊔ Ideal.span {(n : 𝓞 K)}).absNorm = n := by
  let a := (H ⊔ Ideal.span {(m : 𝓞 K)}).absNorm
  let b := (H ⊔ Ideal.span {(n : 𝓞 K)}).absNorm
  have hab : a * b = m * n := by
    rw [← map_mul, norm_split_product K H hH hmn, hH]
  have ha : a ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    have hh := Ideal.absNorm_dvd_absNorm_of_le
      (show Ideal.span {(m : 𝓞 K)} ≤ H ⊔ Ideal.span {(m : 𝓞 K)} from le_sup_right)
    simpa only [Ideal.absNorm_span_natCast] using hh
  have hb : b ∣ n ^ Module.finrank ℤ (𝓞 K) := by
    have hh := Ideal.absNorm_dvd_absNorm_of_le
      (show Ideal.span {(n : 𝓞 K)} ≤ H ⊔ Ideal.span {(n : 𝓞 K)} from le_sup_right)
    simpa only [Ideal.absNorm_span_natCast] using hh
  have han : a.Coprime n := (hmn.pow_left _).coprime_dvd_left ha
  have hbm : b.Coprime m := (hmn.symm.pow_left _).coprime_dvd_left hb
  have ham : a ∣ m := han.dvd_mul_right.mp (hab ▸ dvd_mul_right a b)
  have hbn : b ∣ n := hbm.dvd_mul_left.mp (hab ▸ dvd_mul_left b a)
  have ham_le : a ≤ m := Nat.le_of_dvd hm ham
  have hbn_le : b ≤ n := Nat.le_of_dvd hn hbn
  have ham_eq : a = m := by
    apply le_antisymm ham_le
    by_contra h
    have hlt : a * n < m * n := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) hn
    have hle : a * b ≤ a * n := Nat.mul_le_mul_left a hbn_le
    rw [hab] at hle
    exact (not_lt_of_ge hle) hlt
  refine ⟨ham_eq, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hm
  simpa only [ham_eq] using hab

private theorem norm_product_recover (I J : Ideal (𝓞 K)) {m n : ℕ}
    (hI : I.absNorm = m) (hJ : J.absNorm = n) (hmn : m.Coprime n) :
    I * J ⊔ Ideal.span {(m : 𝓞 K)} = I := by
  have hmI : Ideal.span {(m : 𝓞 K)} ≤ I := by
    rw [← hI]
    exact Ideal.span_singleton_absNorm_le I
  have hnJ : Ideal.span {(n : 𝓞 K)} ≤ J := by
    rw [← hJ]
    exact Ideal.span_singleton_absNorm_le J
  have hc : Ideal.span {(m : 𝓞 K)} ⊔ J = ⊤ := by
    apply le_antisymm le_top
    calc
      ⊤ = Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} :=
        (natCast_ideal_coprime K hmn).symm
      _ ≤ Ideal.span {(m : 𝓞 K)} ⊔ J := sup_le_sup_left hnJ _
  rw [sup_comm, Ideal.sup_mul_eq_of_coprime_right hc, sup_eq_right.mpr hmI]

/-- The actual norm fibers decompose by ideal multiplication for coprime positive norms. -/
def idealNormFiber_mul_equiv {m n : ℕ} (hmn : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    IdealNormFiber K m × IdealNormFiber K n ≃ IdealNormFiber K (m * n) where
  toFun IJ :=
    ⟨⟨IJ.1.1.1 * IJ.2.1.1, by
      intro hz
      rcases Ideal.mul_eq_bot.mp hz with h | h
      · exact IJ.1.1.2 h
      · exact IJ.2.1.2 h⟩, by rw [map_mul, IJ.1.2, IJ.2.2]⟩
  invFun H :=
    (⟨⟨H.1.1 ⊔ Ideal.span {(m : 𝓞 K)},
      ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr H.1.2) le_sup_left)⟩,
      (norm_split_norms K H.1.1 hm hn H.2 hmn).1⟩,
     ⟨⟨H.1.1 ⊔ Ideal.span {(n : 𝓞 K)},
      ne_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr H.1.2) le_sup_left)⟩,
      (norm_split_norms K H.1.1 hm hn H.2 hmn).2⟩)
  left_inv IJ := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact norm_product_recover K IJ.1.1.1 IJ.2.1.1 IJ.1.2 IJ.2.2 hmn
    · apply Subtype.ext
      apply Subtype.ext
      simpa only [mul_comm] using
        norm_product_recover K IJ.2.1.1 IJ.1.1.1 IJ.2.2 IJ.1.2 hmn.symm
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    exact norm_split_product K H.1.1 H.2 hmn

/-- Multiplicativity of the genuine number of nonzero integral ideals of a given norm. -/
theorem idealNormCount_mul {m n : ℕ} (hmn : m.Coprime n) :
    idealNormCount K (m * n) = idealNormCount K m * idealNormCount K n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [idealNormCount, ← Nat.card_congr
    (idealNormFiber_mul_equiv K hmn (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)),
    Nat.card_prod]
  rfl

def idealNormArithmetic : ArithmeticFunction ℕ :=
  ⟨idealNormCount K, idealNormCount_zero K⟩

@[simp] theorem idealNormArithmetic_apply (n : ℕ) :
    idealNormArithmetic K n = idealNormCount K n := rfl

theorem idealNormArithmetic_isMultiplicative : (idealNormArithmetic K).IsMultiplicative :=
  ⟨idealNormCount_one K, fun {_ _} hmn => idealNormCount_mul K hmn⟩

def idealDivisorArithmetic : ArithmeticFunction ℕ :=
  ArithmeticFunction.zeta * idealNormArithmetic K

@[simp] theorem idealDivisorArithmetic_apply (n : ℕ) :
    idealDivisorArithmetic K n = idealDivisorCount K n := by
  exact ArithmeticFunction.zeta_mul_apply

theorem idealDivisorArithmetic_isMultiplicative :
    (idealDivisorArithmetic K).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.mul (idealNormArithmetic_isMultiplicative K)

@[simp] theorem idealDivisorCount_zero : idealDivisorCount K 0 = 0 := by
  simp [idealDivisorCount]

@[simp] theorem idealDivisorCount_one : idealDivisorCount K 1 = 1 := by
  simp [idealDivisorCount]

theorem idealDivisorCount_ge_norm (n : ℕ) : idealNormCount K n ≤ idealDivisorCount K n := by
  by_cases hn : n = 0
  · simp [hn]
  exact Finset.single_le_sum (fun a _ha => Nat.zero_le (idealNormCount K a))
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

theorem idealDivisorCount_pos {n : ℕ} (hn : 0 < n) : 0 < idealDivisorCount K n := by
  have h := Finset.single_le_sum (f := idealNormCount K)
    (fun a _ha => Nat.zero_le (idealNormCount K a))
    (Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn⟩)
  rw [idealNormCount_one K] at h
  exact h

theorem idealDivisorCount_mul {m n : ℕ} (hmn : m.Coprime n) :
    idealDivisorCount K (m * n) = idealDivisorCount K m * idealDivisorCount K n := by
  simpa only [idealDivisorArithmetic_apply] using
    (idealDivisorArithmetic_isMultiplicative K).map_mul_of_coprime hmn

/-- The finite Euler product of the actual divisor coefficient. -/
theorem idealDivisorCount_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    idealDivisorCount K n =
      ∏ p ∈ n.primeFactors, idealDivisorCount K (p ^ n.factorization p) := by
  simpa only [idealDivisorArithmetic_apply, Finsupp.prod, Nat.support_factorization] using
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (idealDivisorArithmetic K) (idealDivisorArithmetic_isMultiplicative K) hn

theorem idealNormCount_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    idealNormCount K n =
      ∏ p ∈ n.primeFactors, idealNormCount K (p ^ n.factorization p) := by
  simpa only [idealNormArithmetic_apply, Finsupp.prod, Nat.support_factorization] using
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      (idealNormArithmetic K) (idealNormArithmetic_isMultiplicative K) hn

theorem idealDivisorCount_prime_pow {p : ℕ} (hp : p.Prime) (v : ℕ) :
    idealDivisorCount K (p ^ v) =
      ∑ j ∈ Finset.range (v + 1), idealNormCount K (p ^ j) := by
  exact Nat.sum_divisors_prime_pow hp

#print axioms idealNormFiber_finite
#print axioms idealNormCount_zero
#print axioms idealNormCount_one
#print axioms idealNormFiber_mul_equiv
#print axioms idealNormCount_mul
#print axioms idealNormArithmetic_isMultiplicative
#print axioms idealDivisorArithmetic_isMultiplicative
#print axioms idealDivisorCount_prod_primeFactors
#print axioms idealDivisorCount_prime_pow

end LambertDigits.Applications.Classical
