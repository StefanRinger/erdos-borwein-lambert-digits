import LambertDigits.NumberFields.Binary.Law.ResonanceArithmetic
import LambertDigits.NumberFields.Binary.Law.SourceBudget
import LambertDigits.NumberFields.Binary.Law.PrimeColors
import LambertDigits.Additive.Model.TameComparisonIdentity

/-!
# Actual source height and source mark

The existing gcd and squarefreeness arithmetic is used without a full-activity
assumption. All large prime squares remain forbidden, even when the prime
in question is inactive.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law

/-- The rough quotient contains exactly the prime factors beyond P. -/
theorem gcd_quotient_primeFactors {Q M P : ℕ}
    (hQ : Q ≠ 0) (hM : M ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ P → M.factorization p ≤ Q.factorization p) :
    (M / Nat.gcd Q M).primeFactors = M.primeFactors.filter (fun p => P < p) := by
  have hdiv : Nat.gcd Q M ∣ M := Nat.gcd_dvd_right Q M
  have hprod : Nat.gcd Q M * (M / Nat.gcd Q M) = M := Nat.mul_div_cancel' hdiv
  have hq : M / Nat.gcd Q M ≠ 0 := by
    intro hz
    apply hM
    rw [← hprod, hz, mul_zero]
  have hfac (p : ℕ) :
      (M / Nat.gcd Q M).factorization p =
        M.factorization p - min (Q.factorization p) (M.factorization p) := by
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply,
      Nat.factorization_gcd hQ hM, Finsupp.inf_apply]
  ext p
  constructor
  · intro hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hpM := hprime.mem_primeFactors (hpdvd.trans (Nat.div_dvd_of_dvd hdiv)) hM
    refine Finset.mem_filter.mpr ⟨hpM, lt_of_not_ge ?_⟩
    intro hsmall
    have hz : (M / Nat.gcd Q M).factorization p = 0 := by
      rw [hfac, min_eq_right (hcap p hprime hsmall), Nat.sub_self]
    have hpos := hprime.factorization_pos_of_dvd hq hpdvd
    omega
  · intro hp
    obtain ⟨hpM, hlarge⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpM
    have hv : 0 < M.factorization p :=
      hprime.factorization_pos_of_dvd hM (Nat.dvd_of_mem_primeFactors hpM)
    have hz : Q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hpQ => (not_le_of_gt hlarge) (honly p hprime hpQ))
    have hvq : (M / Nat.gcd Q M).factorization p ≠ 0 := by
      rw [hfac, hz, Nat.zero_min, Nat.sub_zero]
      omega
    exact hprime.mem_primeFactors (Nat.dvd_of_factorization_pos hvq) hq

/-- A selected subset of large prime factors splits into its actual middle
window and its upper remainder. This is a finite-set identity. -/
theorem active_large_prime_factors_window (P₀ : Set ℕ) (weight : ℕ → ℕ) {P M : ℕ}
    (hM : M ≠ 0) {U : ℝ} (hPU : (P : ℝ) ≤ U) :
    (∑ p ∈ (M.primeFactors.filter (fun p => P < p)).filter (fun p => p ∈ P₀), weight p) =
      (∑ p ∈ (((⌊U⌋₊).primesLE.filter (fun p => P < p)).filter (fun p => p ∈ P₀)).filter
        (fun p => p ∣ M), weight p) +
      (∑ p ∈ M.primeFactors.filter (fun p => p ∈ P₀ ∧ U < (p : ℝ)), weight p) := by
  let F := (M.primeFactors.filter (fun p => P < p)).filter (fun p => p ∈ P₀)
  have hU : 0 ≤ U := (Nat.cast_nonneg P).trans hPU
  have hlo : F.filter (fun p : ℕ => (p : ℝ) ≤ U) =
      ((((⌊U⌋₊).primesLE.filter (fun p => P < p)).filter (fun p => p ∈ P₀)).filter
        (fun p => p ∣ M)) := by
    ext p
    simp only [F, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
    rw [Nat.le_floor_iff hU]
    aesop
  have hhi : F.filter (fun p : ℕ => ¬ (p : ℝ) ≤ U) =
      M.primeFactors.filter (fun p => p ∈ P₀ ∧ U < (p : ℝ)) := by
    ext p
    simp only [F, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨⟨⟨hp, _⟩, hpP⟩, hpU⟩
      exact ⟨hp, hpP, hpU⟩
    · rintro ⟨hp, hpP, hpU⟩
      have hPp : P < p := by exact_mod_cast hPU.trans_lt hpU
      exact ⟨⟨⟨hp, hPp⟩, hpP⟩, hpU⟩
  have hh := Finset.sum_filter_add_sum_filter_not F (fun p : ℕ => (p : ℝ) ≤ U) weight
  rw [hlo, hhi] at hh
  exact hh.symm

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Exact E and U reconstruction at a source divided by one array divisor. -/
theorem gcd_quotient_exponent_unit {Q M P a : ℕ}
    (hQ : Q ≠ 0) (hM : M ≠ 0) (ha : a ∣ Nat.gcd Q M)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ P → M.factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) :
    d.exponent (M / a) = d.exponent (Nat.gcd Q M / a) +
      t * (∑ p ∈ (M.primeFactors.filter (fun p => P < p)).filter (fun p => p ∈ d.factors.P₀), d.factors.primeMultiplier p) ∧
    d.unitMark (M / a) = d.unitMark (Nat.gcd Q M / a) := by
  let A := Nat.gcd Q M
  let q := M / A
  have hAM : A ∣ M := Nat.gcd_dvd_right Q M
  have hprod : A * q = M := Nat.mul_div_cancel' hAM
  obtain ⟨hcop, hsf⟩ := LambertDigits.Additive.Model.gcd_quotient_coprime_squarefree hQ hM honly hcap hsquare
  have hcopd : (A / a).Coprime q := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd ha) hcop
  have hdivprod : (A / a) * q = M / a := by
    calc
      (A / a) * q = q * (A / a) := Nat.mul_comm _ _
      _ = q * A / a := (Nat.mul_div_assoc q ha).symm
      _ = (A * q) / a := by rw [Nat.mul_comm q A]
      _ = M / a := by rw [hprod]
  have hfac : q.primeFactors = M.primeFactors.filter (fun p => P < p) :=
    gcd_quotient_primeFactors hQ hM honly hcap
  have hq0 : q ≠ 0 := by intro hz; apply hM; rw [← hprod, hz, mul_zero]
  have havoid : ∀ p ∈ d.factors.S₀, ¬p ∣ q := by
    intro p hp hpq
    have hpq' := (d.factors.S₀_prime p hp).mem_primeFactors hpq hq0
    rw [hfac] at hpq'
    exact (not_lt_of_ge (hS p hp)) (Finset.mem_filter.mp hpq').2
  constructor
  · rw [← hdivprod, d.exponent_mul_squarefree hcopd hsf havoid]
    simp only [activeOmega, hfac, A]
  · rw [← hdivprod]
    exact d.unitMark_mul_squarefree hcopd hsf havoid

open LambertDigits.Arithmetic.Model.PaperParameter
open WeightedSourceModel

/-- The actual weighted exponent and unchanged mark reconstructed from one source.
The original unweighted large-prime deletion suffices for the enlarged fixed remainder cap. -/
theorem active_source_decomposition (Y : ℝ) (s : Fin (Q Y)) (n v a : ℕ)
    (hnv : n + v ≠ 0) (haQ : a ∣ Q Y) (hanv : a ∣ n + v)
    (hn : n % Q Y = s.val) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + v).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsat : ∀ p : ℕ, p.Prime → p ≤ P Y → ¬p ^ exponentQ Y p ∣ n + v)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + v)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    d.exponent ((n + v) / a) = d.exponent (smallPartial Y s v / a) +
      t * (weightedWindowCount (activePrimes d.factors.P₀ Y) d.factors.primeColor Fin.val (n + v) +
        rest d.factors.P₀ d.factors.primeColor Fin.val Y n v) ∧
    d.unitMark ((n + v) / a) = d.unitMark (smallPartial Y s v / a) := by
  have hcap (p : ℕ) (hp : p.Prime) (hpP : p ≤ P Y) :
      (n + v).factorization p ≤ (Q Y).factorization p := by
    have heQ : exponentQ Y p ≤ (Q Y).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Q_pos Y).ne').mp
        (primePower_dvd_Q (Nat.mem_primesLE.mpr ⟨hpP, hp⟩))
    have hne : ¬exponentQ Y p ≤ (n + v).factorization p := by
      intro h
      exact hsat p hp hpP ((hp.pow_dvd_iff_le_factorization hnv).mpr h)
    exact (lt_of_not_ge hne).le.trans heQ
  have hh := d.gcd_quotient_exponent_unit (Q_pos Y).ne' hnv (Nat.dvd_gcd haQ hanv)
    (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ) hcap hsquare hS
  rw [small_partial_eq_sample Y s n v hn] at hh
  have hcount := active_large_prime_factors_window d.factors.P₀ d.factors.primeMultiplier hnv hPU
  let R := (n + v).primeFactors.filter (fun p => p ∈ d.factors.P₀ ∧ windowUpper Y < (p : ℝ))
  have hR : R.card ≤ w Y := by
    apply (Finset.card_le_card ?_).trans hrest
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
  have hweight : (∑ p ∈ R, (d.factors.primeColor p).val) ≤ cap (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) Y := by
    calc
      _ ≤ ∑ _p ∈ R, weightBound (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) :=
        Finset.sum_le_sum (fun p _ => weight_le_bound Fin.val (d.factors.primeColor p))
      _ = R.card * weightBound (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) := by simp
      _ ≤ w Y * weightBound (Fin.val : Fin (d.factors.maxMultiplier + 1) → ℕ) := Nat.mul_le_mul_right _ hR
      _ = _ := Nat.mul_comm _ _
  have hrestEq : rest d.factors.P₀ d.factors.primeColor Fin.val Y n v =
      ∑ p ∈ R, d.factors.primeMultiplier p := by
    rw [rest, min_eq_right hweight]
    exact Finset.sum_congr rfl (fun p hp => d.factors.primeColor_active (Finset.mem_filter.mp hp).2.1)
  have hmiddle : weightedWindowCount (activePrimes d.factors.P₀ Y) d.factors.primeColor Fin.val (n + v) =
      ∑ p ∈ (activePrimes d.factors.P₀ Y).filter (fun p => p ∣ n + v), d.factors.primeMultiplier p := by
    unfold weightedWindowCount
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hp0 : p ∈ d.factors.P₀ <;> simp [hp0]
  rw [hcount] at hh
  rw [hmiddle, hrestEq]
  simpa only [activePrimes, LambertDigits.NumberFields.Galois.ActiveSourceModel.activePrimes, meanPrimes, R] using hh

#print axioms gcd_quotient_exponent_unit
#print axioms active_source_decomposition
end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
