import LambertDigits.Certificates.E2PrimeModelLocal
import LambertDigits.Certificates.E2MarkLaw
import Mathlib.Data.Rat.BigOperators

/-! Exact CRT domination of the finite prime-valuation subdistribution by the
original periodic gcd mark law. There is no numerical or distributional hypothesis. -/

open Finset MeasureTheory LambertDigits.Averages LambertDigits.Averages.Ordinary
open scoped BigOperators

namespace LambertDigits.Certificates
noncomputable section

private theorem e2_tuple_match (S : Finset ℕ) (H : ℕ)
    (a : ↥S → ℕ) (v : ↥S → Fin H) :
    (∏ p : ↥S, if a p = (v p : ℕ) then (1 : ℝ) else 0) =
      if ∀ p, a p = (v p : ℕ) then 1 else 0 := by
  classical
  by_cases h : ∀ p, a p = (v p : ℕ)
  · simp [h]
  · rw [if_neg h]
    obtain ⟨p, hp⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ p) (by simp [hp])

/-- Different retained valuation tuples describe disjoint events. -/
theorem e2_tuple_histogram_le (S : Finset ℕ) (H u : ℕ) (a : ↥S → ℕ) :
    (∑ v : ↥S → Fin H,
      if e2PrimeTupleMark S H v = u then
        ∏ p : ↥S, if a p = (v p : ℕ) then (1 : ℝ) else 0
      else 0) ≤
    if (∏ p : ↥S, ordCompl[2] (a p + 1)) = u then 1 else 0 := by
  classical
  simp_rw [e2_tuple_match]
  by_cases hgood : ∀ p, a p < H
  · let v : ↥S → Fin H := fun p => ⟨a p, hgood p⟩
    have hmatch (w : ↥S → Fin H) : (∀ p, a p = (w p : ℕ)) ↔ w = v := by
      constructor
      · intro h
        funext p
        exact Fin.ext (h p).symm
      · rintro rfl
        exact fun _ => rfl
    simp_rw [hmatch]
    rw [sum_eq_single v]
    · simp [v, e2PrimeTupleMark]
      exact le_rfl
    · intro w hw hwv
      simp [hwv]
    · intro hv
      exact (hv (mem_univ v)).elim
  · obtain ⟨p, hp⟩ := not_forall.mp hgood
    have hnomatch (v : ↥S → Fin H) : ¬ ∀ q, a q = (v q : ℕ) := by
      intro h
      exact hp ((h p) ▸ (v p).isLt)
    simp only [hnomatch, if_false, sum_const_zero]
    split_ifs <;> norm_num

/-- Exact independent joint probabilities for retained prime valuations. -/
theorem e2_uniform_valuation_tuple {M H : ℕ} [NeZero M]
    (hH : ∀ p ∈ M.primeFactors, H ≤ M.factorization p)
    (v : ↥M.primeFactors → Fin H) :
    uniformMean (fun n : ZMod M => ∏ p : ↥M.primeFactors,
      if truncatedValuation p.val (M.factorization p.val) n.val = (v p : ℕ)
      then (1 : ℝ) else 0) =
    ∏ p : ↥M.primeFactors, (e2LocalPrimeWeight p.val (v p).val : ℝ) := by
  classical
  let f : ∀ p : ↥M.primeFactors, ZMod (p.val ^ M.factorization p.val) → ℝ :=
    fun p x => if truncatedValuation p.val (M.factorization p.val) x.val = (v p : ℕ)
      then 1 else 0
  calc
    _ = uniformMean (fun n : ZMod M => ∏ p : ↥M.primeFactors,
        f p (ZMod.equivPi M (NeZero.ne M) n p)) := by
      congr 1
      funext n
      apply prod_congr rfl
      intro p hp
      simp only [f, e2_equivPi_val, truncatedValuation_mod]
    _ = ∏ p : ↥M.primeFactors, uniformMean (f p) := e2_uniform_prime_product f
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      exact e2_uniform_valuation_atom (Nat.prime_of_mem_primeFactors p.property)
        ((v p).isLt.trans_le (hH p.val p.property))

/-- The explicit finite product histogram is a lower subdistribution of a full
uniform gcd mark. Only the chosen valuation cutoff is discarded. -/
theorem e2LowerMarkMass_le_uniform_gcd {M H : ℕ} [NeZero M]
    (hH : ∀ p ∈ M.primeFactors, H ≤ M.factorization p) (u : ℕ) :
    (e2LowerMarkMass M.primeFactors H u : ℝ) ≤
      uniformMean (fun n : ZMod M =>
        if LambertDigits.Digits.Laws.markU (n.val.gcd M) = u then (1 : ℝ) else 0) := by
  classical
  have heq : (e2LowerMarkMass M.primeFactors H u : ℝ) =
      uniformMean (fun n : ZMod M => ∑ v : ↥M.primeFactors → Fin H,
        if e2PrimeTupleMark M.primeFactors H v = u then
          ∏ p : ↥M.primeFactors,
            if truncatedValuation p.val (M.factorization p.val) n.val = (v p : ℕ)
            then (1 : ℝ) else 0
        else 0) := by
    rw [uniformMean_sum]
    unfold e2LowerMarkMass
    push_cast
    apply sum_congr rfl
    intro v hv
    by_cases h : e2PrimeTupleMark M.primeFactors H v = u
    · simp only [h, if_true, Rat.cast_prod]
      exact (e2_uniform_valuation_tuple hH v).symm
    · simp [h, uniformMean]
  rw [heq]
  unfold uniformMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro n hn
  have h := e2_tuple_histogram_le M.primeFactors H u
    (fun p => truncatedValuation p.val (M.factorization p.val) n.val)
  rw [e2_mark_gcd_prime_product (NeZero.ne M)]
  have hprod : (∏ p : ↥M.primeFactors,
      ordCompl[2] (truncatedValuation p.val (M.factorization p.val) n.val + 1)) =
      ∏ p ∈ M.primeFactors,
        ordCompl[2] (truncatedValuation p (M.factorization p) n.val + 1) :=
    by
      convert (prod_coe_sort M.primeFactors (fun p : ℕ =>
        ordCompl[2] (truncatedValuation p (M.factorization p) n.val + 1))) using 1
  simpa only [hprod] using h

/-- Specialization to the exact original period from the elementary mark-density
construction. The upper exponent bound avoids evaluating that period. -/
theorem e2LowerMarkMass_le_periodicMean (K H u : ℕ) (hH : H ≤ 2 * K + 2) :
    (e2LowerMarkMass K.primesLE H u : ℝ) ≤
      uniformMean (fun n : ZMod (LambertDigits.Digits.Laws.markPeriod K) =>
        if LambertDigits.Digits.Laws.periodicMark K n.val = u then (1 : ℝ) else 0) := by
  have hcap : ∀ p ∈ (LambertDigits.Digits.Laws.markPeriod K).primeFactors,
      H ≤ (LambertDigits.Digits.Laws.markPeriod K).factorization p := by
    intro p hp
    rw [e2_markPeriod_primeFactors] at hp
    obtain ⟨hpK, hpprime⟩ := Nat.mem_primesLE.mp hp
    exact hH.trans (LambertDigits.Digits.Laws.factorization_markPeriod_ge hpprime hpK)
  have hgen := e2LowerMarkMass_le_uniform_gcd hcap u
  rw [e2_markPeriod_primeFactors] at hgen
  convert hgen using 1
  unfold LambertDigits.Digits.Laws.periodicMark
  exact congrArg (fun inst : Fintype (ZMod (LambertDigits.Digits.Laws.markPeriod K)) =>
    @uniformMean (ZMod (LambertDigits.Digits.Laws.markPeriod K)) ℝ inst inferInstance
      (fun n => if LambertDigits.Digits.Laws.markU (n.val.gcd (LambertDigits.Digits.Laws.markPeriod K)) = u
        then (1 : ℝ) else 0)) (Subsingleton.elim _ _)

/-- The finite prime histogram is genuinely dominated by the original periodic
mark law, with the same singleton convention used by the certificate. -/
theorem e2LowerMarkMass_le_periodicMarkLaw (K H u : ℕ) (hH : H ≤ 2 * K + 2) :
    (e2LowerMarkMass K.primesLE H u : ℝ) ≤ (periodicMarkLaw K).real {u} := by
  have h := e2LowerMarkMass_le_periodicMean K H u hH
  rw [← integral_periodicMarkLaw K (fun t => if t = u then (1 : ℝ) else 0)] at h
  have heq : (∫ t, if t = u then (1 : ℝ) else 0 ∂periodicMarkLaw K) =
      (periodicMarkLaw K).real {u} := by
    simpa only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply] using
      (integral_indicator_one (μ := periodicMarkLaw K) (measurableSet_singleton u))
  exact heq ▸ h

#print axioms e2_uniform_valuation_tuple
#print axioms e2LowerMarkMass_le_uniform_gcd
#print axioms e2LowerMarkMass_le_periodicMarkLaw

end
end LambertDigits.Certificates
