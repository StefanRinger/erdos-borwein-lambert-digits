import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandExpectation
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.CRTComparison
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.MonomialBudgets
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Comparing multilinear polynomials on progressions

The two polynomial errors in Lemma are sums of distinct monomials. This file
keeps the exact error budget before the band-degree and Mertens estimates are
inserted. In particular, no power of the progression modulus occurs here.
-/

open Finset

namespace LambertDigits.Averages

/-- Finite complex expectations commute with finite sums.
-/
theorem Sample.complexMean_sum {α ι : Type*} (S : Sample α) (s : Finset ι)
    (f : ι → α → ℂ) :
    S.complexMean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, S.complexMean (f i) := by
  simp only [Sample.complexMean, mul_sum]
  exact sum_comm

open Classical in
/-- The independent mean of a monomial agrees with its complete CRT mean, even
when only a subset of the available coordinates occurs.
-/
theorem norm_progression_monomial_sub_independent_le {ι : Type*} [Fintype ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ) (hL : ∀ i, Nat.Coprime L (q i))
    (f : ∀ i, ZMod (q i) → ℂ) (G : ℝ) (hG : ∀ i, ∑ v, ‖f i v‖ ≤ G)
    (E : Finset ι) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∏ i ∈ E, f i (((L : ℤ) * k + s : ℤ) : ZMod (q i))) -
      uniformMean (fun x : ∀ i, ZMod (q i) => ∏ i ∈ E, f i (x i))‖ ≤
      G ^ E.card / ((b : ℝ) - a) := by
  let qE : E → ℕ := fun i => q i
  let : ∀ i : E, NeZero (qE i) := fun i => inferInstanceAs (NeZero (q i.val))
  let : NeZero (∏ i : E, qE i) := ⟨prod_ne_zero_iff.mpr fun i _ => NeZero.ne _⟩
  have hp : Pairwise (fun i j : E => Nat.Coprime (qE i) (qE j)) := by
    intro i j hij
    exact hpair (fun h => hij (Subtype.ext h))
  have hLE : Nat.Coprime L (∏ i : E, qE i) :=
    Nat.coprime_fintype_prod_right_iff.mpr fun i => hL i
  have h := norm_progression_crt_prod_sub_prod_mean_le_pow qE hp a b hab L s hLE
    (fun i => f i) G (fun i => hG i)
  rw [uniformMean_pi_prod_subset]
  simp only [← prod_coe_sort E]
  simpa only [qE, Fintype.card_coe] using h

open Classical in
/-- Summing the individual CRT errors gives the total polynomial discrepancy.
The monomial family is a finset, so each monomial occurs once.
-/
theorem norm_progression_polynomial_sub_independent_le {ι : Type*} [Fintype ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ) (hL : ∀ i, Nat.Coprime L (q i))
    (f : ∀ i, ZMod (q i) → ℂ) (G : ℝ) (hG : ∀ i, ∑ v, ‖f i v‖ ≤ G)
    (A : Finset (Finset ι)) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∑ E ∈ A, ∏ i ∈ E, f i (((L : ℤ) * k + s : ℤ) : ZMod (q i))) -
      uniformMean (fun x : ∀ i, ZMod (q i) => ∑ E ∈ A, ∏ i ∈ E, f i (x i))‖ ≤
      (∑ E ∈ A, G ^ E.card) / ((b : ℝ) - a) := by
  rw [Sample.complexMean_sum, uniformMean_sum, ← sum_sub_distrib, sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum fun E _ =>
    norm_progression_monomial_sub_independent_le q hpair a b hab L s hL f G hG E)

open Classical in
/-- A modulus cutoff and reciprocal-mass estimate give the complete polynomial
rounding term of Lemma. The cutoff is a hypothesis only of this intermediate lemma.
-/
theorem norm_progression_polynomial_sub_independent_le_log {ι : Type*} [Fintype ι]
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ) (hL : ∀ i, Nat.Coprime L (q i))
    (f : ∀ i, ZMod (q i) → ℂ) (G Q C : ℝ) (hG : 0 ≤ G) (hQ : 1 < Q)
    (hbudget : ∀ i, ∑ v, ‖f i v‖ ≤ G) (A : Finset (Finset ι))
    (hmod : ∀ E ∈ A, (∏ i ∈ E, (q i : ℝ)) ≤ Q)
    (hmass : (∑ i, (1 : ℝ) / q i) ≤ Real.log (Real.log Q) + C) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∑ E ∈ A, ∏ i ∈ E, f i (((L : ℤ) * k + s : ℤ) : ZMod (q i))) -
      uniformMean (fun x : ∀ i, ZMod (q i) => ∑ E ∈ A, ∏ i ∈ E, f i (x i))‖ ≤
      (Q * Real.exp (C * G) * (Real.log Q) ^ G) / ((b : ℝ) - a) := by
  refine (norm_progression_polynomial_sub_independent_le q hpair a b hab L s hL
    f G hbudget A).trans ?_
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast sub_nonneg.mpr hab.le)
  exact sum_indexedMonomialBudgets_le_log q univ A G Q C hG hQ
    (fun i _ => NeZero.pos (q i)) (fun E _ => mem_powerset.mpr (subset_univ E)) hmod hmass

open Classical in
/-- Expanding disjoint band polynomials and applying their modulus bound gives
one of the two rounding errors in Lemma.
-/
theorem norm_progression_bandPolynomials_sub_independent_le_log
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : κ → ℕ) [∀ p, NeZero (q p)]
    (hpair : Pairwise (fun p r => Nat.Coprime (q p) (q r)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ) (hL : ∀ p, Nat.Coprime L (q p))
    (f : ∀ p, ZMod (q p) → ℂ) (G Q C : ℝ) (hG : 0 ≤ G) (hQ : 1 < Q)
    (hbudget : ∀ p, ∑ v, ‖f p v‖ ≤ G)
    (I : ι → Finset κ) (A : ι → Finset (Finset κ))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (m : ι → ℕ) (y : ι → ℝ) (hy : ∀ i, 1 ≤ y i)
    (hA : ∀ i E, E ∈ A i → E ⊆ I i ∧ E.card ≤ m i)
    (hbound : ∀ i p, p ∈ I i → (q p : ℝ) ≤ y i)
    (hprod : (∏ i, y i ^ m i) ≤ Q)
    (hmass : (∑ p, (1 : ℝ) / q p) ≤ Real.log (Real.log Q) + C) :
    ‖(intervalSample a b hab).complexMean
        (fun k => ∏ i, ∑ E ∈ A i, ∏ p ∈ E, f p (((L : ℤ) * k + s : ℤ) : ZMod (q p))) -
      uniformMean (fun x : ∀ p, ZMod (q p) => ∏ i, ∑ E ∈ A i, ∏ p ∈ E, f p (x p))‖ ≤
      (Q * Real.exp (C * G) * (Real.log Q) ^ G) / ((b : ℝ) - a) := by
  have hsub : ∀ i E, E ∈ A i → E ⊆ I i := fun i E hE => (hA i E hE).1
  simp_rw [prod_bandPolynomials_eq_sum I A hdisj hsub]
  apply norm_progression_polynomial_sub_independent_le_log q hpair a b hab L s hL
    f G Q C hG hQ hbudget (bandMonomialFamily A) _ hmass
  intro E hE
  exact (prod_le_of_mem_bandMonomialFamily I A hdisj m (fun p => (q p : ℝ)) y
    (fun _ => Nat.cast_nonneg _) hy hA hbound hE).trans hprod

open Classical in
/-- The real-valued form of the band polynomial comparison controls the remainder
envelope in Lemma.
-/
theorem abs_progression_bandPolynomials_sub_independent_le_log
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : κ → ℕ) [∀ p, NeZero (q p)]
    (hpair : Pairwise (fun p r => Nat.Coprime (q p) (q r)))
    (a b : ℤ) (hab : a < b) (L : ℕ) (s : ℤ) (hL : ∀ p, Nat.Coprime L (q p))
    (f : ∀ p, ZMod (q p) → ℝ) (G Q C : ℝ) (hG : 0 ≤ G) (hQ : 1 < Q)
    (hbudget : ∀ p, ∑ v, |f p v| ≤ G)
    (I : ι → Finset κ) (A : ι → Finset (Finset κ))
    (hdisj : Pairwise fun i j => Disjoint (I i) (I j))
    (m : ι → ℕ) (y : ι → ℝ) (hy : ∀ i, 1 ≤ y i)
    (hA : ∀ i E, E ∈ A i → E ⊆ I i ∧ E.card ≤ m i)
    (hbound : ∀ i p, p ∈ I i → (q p : ℝ) ≤ y i)
    (hprod : (∏ i, y i ^ m i) ≤ Q)
    (hmass : (∑ p, (1 : ℝ) / q p) ≤ Real.log (Real.log Q) + C) :
    |(intervalSample a b hab).mean
        (fun k => ∏ i, ∑ E ∈ A i, ∏ p ∈ E, f p (((L : ℤ) * k + s : ℤ) : ZMod (q p))) -
      uniformMean (fun x : ∀ p, ZMod (q p) => ∏ i, ∑ E ∈ A i, ∏ p ∈ E, f p (x p))| ≤
      (Q * Real.exp (C * G) * (Real.log Q) ^ G) / ((b : ℝ) - a) := by
  have hc : ∀ p, ∑ v, ‖(f p v : ℂ)‖ ≤ G := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hbudget
  have h := norm_progression_bandPolynomials_sub_independent_le_log q hpair a b hab L s
    hL (fun p v => (f p v : ℂ)) G Q C hG hQ hc I A hdisj m y hy hA hbound hprod hmass
  simp_rw [← Complex.ofReal_prod, ← Complex.ofReal_sum, ← Complex.ofReal_prod] at h
  rw [Sample.complexMean_ofReal, uniformMean_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end LambertDigits.Averages
