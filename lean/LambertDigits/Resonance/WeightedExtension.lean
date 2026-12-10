import LambertDigits.Resonance.WeightedDivisors
import LambertDigits.Resonance.ProfileBounds

/-! # The divisor transform as an invariant extension of a squarefree weight -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.WeightedLambert
open LambertDigits.Resonance.Lattice ZeroBlocks

private def divisorProduct (s : Multiset ℕ) : ℕ := (s.map (fun v => v + 1)).prod

private theorem divisorCount_split (Q : Set ℕ) {n : ℕ} (hn : 0 < n) :
    n.divisors.card = divisorProduct (exponents Q n) * divisorProduct (exponents Qᶜ n) := by
  have hc (P : Set ℕ) (hP : P = Qᶜ) : n.primeFactors.filter (fun p => p ∈ P) =
      n.primeFactors.filter (fun p => ¬p ∈ Q) := by
    ext p
    simp [hP]
  rw [Nat.card_divisors hn.ne']
  unfold divisorProduct exponents
  rw [hc Qᶜ rfl]
  simpa only [Multiset.map_map, Function.comp_def, prod_eq_multiset_prod] using
    (prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ∈ Q)
      (fun p => n.factorization p + 1)).symm

/-- The quotient here is exact for each exponent of the integer being counted. -/
private def exponentSum (D : ℕ) (s : Multiset ℕ) : ℕ :=
  (s.map (fun v => D * v / (v + 1))).sum

private theorem local_sum (Q : Set ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, distinctCount Q d) = exponentSum n.divisors.card (exponents Q n) := by
  rw [sum_distinctCount Q hn]
  calc
    _ = ∑ p ∈ n.primeFactors.filter (fun p => p ∈ Q),
        n.divisors.card * n.factorization p / (n.factorization p + 1) := by
      apply sum_congr rfl
      intro p hp
      rw [← divisorCount_div_prime hn (mem_filter.mp hp).1,
        Nat.mul_div_cancel _ (Nat.succ_pos _)]
    _ = _ := by
      simp only [exponentSum, exponents, Multiset.map_map, Function.comp_def, sum_eq_multiset_sum]

theorem coefficient_distinctCount_invariant (Q : Set ℕ) :
    ExponentInvariant Q (coefficient (distinctCount Q)) := by
  intro m n hm hn h h'
  have he : m.divisors.card = n.divisors.card := by
    rw [divisorCount_split Q hm, divisorCount_split Q hn, h, h']
  unfold coefficient
  rw [local_sum Q hm, local_sum Q hn, he, h]

private theorem divisorCount_bound {n : ℕ} (hn : 0 < n) :
    n.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors n := by
  rw [Nat.card_divisors hn.ne']
  simp only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun p _ => Nat.succ_le_of_lt Nat.lt_two_pow_self

/-- Comparison with the total prime factor count bounds the doubled coefficient by 4^Ω. -/
theorem coefficient_growth {w : ℕ → ℕ} (hw : ∀ n, w n ≤ ArithmeticFunction.cardFactors n) :
    ExponentialGrowth (coefficient w) := by
  refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
  intro n hn
  have hle : coefficient w n ≤ coefficient ArithmeticFunction.cardFactors n := by
    unfold coefficient
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
      (sum_le_sum (fun d _ => hw d))) (by norm_num)
  have hzero : 0 ≤ coefficient w n := by unfold coefficient; positivity
  have hnat : ArithmeticFunction.cardFactors n * n.divisors.card ≤
      4 ^ ArithmeticFunction.cardFactors n := by
    calc
      _ ≤ 2 ^ ArithmeticFunction.cardFactors n * 2 ^ ArithmeticFunction.cardFactors n :=
        Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (divisorCount_bound hn)
      _ = _ := by rw [← mul_pow, show 2 * 2 = 4 by rfl]
  rw [abs_of_nonneg (by exact_mod_cast hzero : (0 : ℝ) ≤ coefficient w n), one_mul]
  apply le_trans (Int.cast_le.mpr hle)
  rw [coefficient_cardFactors hn]
  exact_mod_cast hnat

theorem distinctCount_extension (Q : Set ℕ) :
    Extension Q (fun n => (distinctCount Q n : ℤ) * tauCoefficients n)
      (coefficient (distinctCount Q)) :=
  ⟨coefficient_growth (distinctCount_le_cardFactors Q), coefficient_distinctCount_invariant Q,
    fun _ hn hsq => coefficient_distinctCount_squarefree Q hn hsq⟩

theorem cardFactors_extension :
    Extension {p : ℕ | p.Prime} (fun n => (ArithmeticFunction.cardFactors n : ℤ) *
      tauCoefficients n) (coefficient ArithmeticFunction.cardFactors) := by
  refine ⟨coefficient_growth (fun _ => le_rfl), ?_, fun _ hn _ => coefficient_cardFactors hn⟩
  intro m n hm hn h h'
  have he : m.divisors.card = n.divisors.card := by
    rw [divisorCount_split {p : ℕ | p.Prime} hm,
      divisorCount_split {p : ℕ | p.Prime} hn, h, h']
  have hsum : ArithmeticFunction.cardFactors m = ArithmeticFunction.cardFactors n := by
    rw [← totalCount_all, ← totalCount_all]
    exact congrArg Multiset.sum h
  rw [coefficient_cardFactors hm, coefficient_cardFactors hn, he, hsum]

end LambertDigits.Resonance.WeightedLambert
