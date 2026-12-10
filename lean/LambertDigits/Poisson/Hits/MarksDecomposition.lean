import LambertDigits.Digits.Laws.MarksMoment
import LambertDigits.Arithmetic.Model.PrimeDecomposition
import LambertDigits.Arithmetic.Model.MinusArray

/-!
# Exponent and mark when adjoining simple large prime factors

In the binary case, every simple prime factor coprime to the small
part contributes exactly one to v₂(τ) and leaves U unchanged.
The statements in this module are finite arithmetic identities.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

/-- Multiplicativity of the literal divisor count. -/
theorem tau_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.tau (a * b) =
      LambertDigits.Digits.Foundation.BinaryObstruction.tau a * LambertDigits.Digits.Foundation.BinaryObstruction.tau b := by
  have hσ : (ArithmeticFunction.sigma 0).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_sigma
  simpa only [ArithmeticFunction.sigma_zero_apply, LambertDigits.Digits.Foundation.BinaryObstruction.tau] using
    hσ.map_mul_of_coprime hab

/-- For a positive squarefree remainder, τ is exactly a power of two. -/
theorem tau_squarefree {b : ℕ} (hb : b ≠ 0) (hsq : Squarefree b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.tau b = 2 ^ LambertDigits.Digits.Laws.omega b := by
  have hfac : ∀ p ∈ b.primeFactors, b.factorization p = 1 := by
    intro p hp
    have hle := (Nat.squarefree_iff_factorization_le_one hb).mp hsq p
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hb
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [LambertDigits.Digits.Foundation.BinaryObstruction.tau, Nat.card_divisors hb]
  have hprod : (∏ p ∈ b.primeFactors, (b.factorization p + 1)) =
      ∏ _p ∈ b.primeFactors, (2 : ℕ) := by
    apply prod_congr rfl
    intro p hp
    rw [hfac p hp]
  rw [hprod]
  have hω : LambertDigits.Digits.Laws.omega b = b.primeFactors.card := LambertDigits.Arithmetic.Model.array_omega_eq_card b
  simp [hω]

/-- The local exponent is a valuation of the divisor count, without rounding. -/
theorem vTau_eq_factorization (n : ℕ) :
    LambertDigits.Digits.Laws.vTau n = (LambertDigits.Digits.Foundation.BinaryObstruction.tau n).factorization 2 := by
  exact (Nat.factorization_def _ Nat.prime_two).symm

/-- Additivity of v₂(τ) on coprime positive factors. -/
theorem vTau_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) :
    LambertDigits.Digits.Laws.vTau (a * b) = LambertDigits.Digits.Laws.vTau a + LambertDigits.Digits.Laws.vTau b := by
  simp only [vTau_eq_factorization, tau_mul_coprime hab,
    Nat.factorization_mul (LambertDigits.Digits.Laws.tau_pos ha).ne' (LambertDigits.Digits.Laws.tau_pos hb).ne',
    Finsupp.add_apply]

/-- The squarefree remainder has exponent equal to its number of prime factors. -/
theorem vTau_squarefree {b : ℕ} (hb : b ≠ 0) (hsq : Squarefree b) :
    LambertDigits.Digits.Laws.vTau b = LambertDigits.Digits.Laws.omega b := by
  rw [vTau_eq_factorization, tau_squarefree hb hsq, Nat.factorization_pow]
  simp [Nat.prime_two.factorization]

/-- The odd mark is also multiplicative on coprime factors. -/
theorem markU_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    LambertDigits.Digits.Laws.markU (a * b) = LambertDigits.Digits.Laws.markU a * LambertDigits.Digits.Laws.markU b := by
  simp only [LambertDigits.Digits.Laws.markU_eq_ordCompl, tau_mul_coprime hab, Nat.ordCompl_mul]

/-- Every simple prime factor carries mark one. -/
theorem markU_squarefree {b : ℕ} (hb : b ≠ 0) (hsq : Squarefree b) :
    LambertDigits.Digits.Laws.markU b = 1 := by
  rw [LambertDigits.Digits.Laws.markU_eq_ordCompl, tau_squarefree hb hsq]
  exact Nat.ordCompl_self_pow Nat.prime_two

/-- The joint exact identity for exponent and mark in the comparison
with a small part and a squarefree large remainder. -/
theorem tau_smallPart_squarefreeRest {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) (hsq : Squarefree b) :
    LambertDigits.Digits.Laws.vTau (a * b) = LambertDigits.Digits.Laws.vTau a + LambertDigits.Digits.Laws.omega b ∧
    LambertDigits.Digits.Laws.markU (a * b) = LambertDigits.Digits.Laws.markU a := by
  constructor
  · rw [vTau_mul_coprime ha hb hab, vTau_squarefree hb hsq]
  · rw [markU_mul_coprime hab, markU_squarefree hb hsq, mul_one]

/-- The local valuation of an exponent is at most that exponent. -/
theorem padic_two_succ_le (a : ℕ) : padicValNat 2 (a + 1) ≤ a := by
  rw [← Nat.factorization_def _ Nat.prime_two]
  exact Nat.le_of_lt_succ (Nat.factorization_lt 2 (Nat.succ_ne_zero a))

/-- The binary divisor valuation as a sum of local contributions. -/
theorem vTau_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    LambertDigits.Digits.Laws.vTau n =
      ∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p + 1) := by
  rw [vTau_eq_factorization, LambertDigits.Digits.Foundation.BinaryObstruction.tau, Nat.card_divisors hn]
  rw [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero (n.factorization p))]
  simp only [Nat.factorization_def _ Nat.prime_two]

/-- The small exponent budget is controlled by Ω, including at higher
prime powers. -/
theorem vTau_le_totalFactors {n : ℕ} (hn : n ≠ 0) :
    LambertDigits.Digits.Laws.vTau n ≤ ArithmeticFunction.cardFactors n := by
  rw [vTau_eq_sum_primeFactors hn, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]
  exact sum_le_sum (fun p _ => padic_two_succ_le _)

theorem vTau_div_le_totalFactors {A d : ℕ} (hA : A ≠ 0) (hdA : d ∣ A) :
    LambertDigits.Digits.Laws.vTau (A / d) ≤ ArithmeticFunction.cardFactors A := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdA (Nat.pos_of_ne_zero hA)
  have hquot : A / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hdA) hd).ne'
  have hmul := ArithmeticFunction.cardFactors_mul hquot hd.ne'
  rw [Nat.div_mul_cancel hdA] at hmul
  have hle := vTau_le_totalFactors hquot
  omega

/-- The part of the exponent shift determined by primes up to D. -/
def smallTauExponent (D n : ℕ) : ℕ :=
  ∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D n, padicValNat 2 (n.factorization p + 1)

/-- The part above D, independent of the dilation. -/
def largeTauExponent (D n : ℕ) : ℕ :=
  ∑ p ∈ LambertDigits.Arithmetic.Model.largePrimeFactors D n, padicValNat 2 (n.factorization p + 1)

theorem vTau_split (D : ℕ) {n : ℕ} (hn : n ≠ 0) :
    LambertDigits.Digits.Laws.vTau n = largeTauExponent D n + smallTauExponent D n := by
  rw [vTau_eq_sum_primeFactors hn]
  have h := sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ D)
    (fun p => padicValNat 2 (n.factorization p + 1))
  simpa only [smallTauExponent, largeTauExponent, LambertDigits.Arithmetic.Model.smallPrimeFactors,
    LambertDigits.Arithmetic.Model.largePrimeFactors, not_le, Nat.add_comm] using h.symm

/-- Dividing by d≤D changes no local exponent above D. -/
theorem largeTauExponent_div {D A d : ℕ} (hA : A ≠ 0) (hd : 0 < d)
    (hdiv : d ∣ A) (hdD : d ≤ D) :
    largeTauExponent D (A / d) = largeTauExponent D A := by
  unfold largeTauExponent
  rw [LambertDigits.Arithmetic.Model.large_prime_factors_div hA hd hdiv hdD]
  apply sum_congr rfl
  intro p hp
  have hpD : D < p := (mem_filter.mp hp).2
  have hpnd : ¬p ∣ d := fun hpd => by
    have := Nat.le_of_dvd hd hpd
    omega
  rw [Nat.factorization_div hdiv, Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_not_dvd hpnd, Nat.sub_zero]

/-- The small exponent is bounded by exactly the existing deletion quantity. -/
theorem smallTauExponent_div_le {D A d : ℕ} (hA : A ≠ 0) (hdiv : d ∣ A) :
    smallTauExponent D (A / d) ≤ LambertDigits.Arithmetic.Model.smallOmega D A := by
  have hsub := LambertDigits.Arithmetic.Model.small_prime_factors_div_subset (D := D) hA hdiv
  unfold smallTauExponent LambertDigits.Arithmetic.Model.smallOmega
  calc
    _ ≤ ∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D (A / d), A.factorization p := by
      apply sum_le_sum
      intro p hp
      refine (padic_two_succ_le _).trans ?_
      rw [Nat.factorization_div hdiv, Finsupp.tsub_apply]
      exact Nat.sub_le _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

theorem vTau_div_split {D A d : ℕ} (hA : A ≠ 0) (hd : 0 < d)
    (hdiv : d ∣ A) (hdD : d ≤ D) :
    LambertDigits.Digits.Laws.vTau (A / d) = largeTauExponent D A + smallTauExponent D (A / d) := by
  have hquot : A / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hdiv) hd).ne'
  rw [vTau_split D hquot, largeTauExponent_div hA hd hdiv hdD]

/-- The hypothetical codegree for the binary τ exponent before adding
the mark coordinate. The quantifier covers all hypothetical landing values. -/
theorem tau_hypothetical_minus_codegree {ds full : Finset ℕ} {D : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    {x₀ ell L s t t' y y' m₁ B₁ : ℕ} {gut : Prop} (A : ℕ → ℕ)
    (hA : ∀ v, A v ≠ 0)
    (hdA : ∀ d ∈ ds, ∀ v, d ∣ s + v → d ∣ A v) (htt' : t ≠ t') :
    ((LambertDigits.Arithmetic.Model.rawMinusTargetList ds x₀ ell L s
      (fun d v => LambertDigits.Digits.Laws.vTau (A v / d))
      (LambertDigits.Arithmetic.Model.arithRetained gut full D s m₁ B₁ A) t y) ∩
     (LambertDigits.Arithmetic.Model.rawMinusTargetList ds x₀ ell L s
      (fun d v => LambertDigits.Digits.Laws.vTau (A v / d))
      (LambertDigits.Arithmetic.Model.arithRetained gut full D s m₁ B₁ A) t' y')).card ≤ 2 * B₁ + 1 := by
  apply LambertDigits.Arithmetic.Model.hypothetical_minus_codegree hpos htt'
    (fun v => largeTauExponent D (A v))
    (fun d v => smallTauExponent D (A v / d))
  · intro d hd v _ hdv
    exact vTau_div_split (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (smallTauExponent_div_le (hA v) (hdA d hd v hdv)).trans hv.2.2

#print axioms tau_hypothetical_minus_codegree
#print axioms tau_smallPart_squarefreeRest
#print axioms markU_squarefree

end LambertDigits.Poisson.Hits
