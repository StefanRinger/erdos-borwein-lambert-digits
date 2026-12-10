import LambertDigits.Additive.ActiveRemainderScale
import LambertDigits.Additive.ColoredPoissonBudget
import LambertDigits.Arithmetic.Model.Exceptions

/-! # Actual active large-prime counts and their local first moment

All quantities are evaluated on the genuine shifted source n+t. The finite
sample bound is per offset and therefore incurs no union over all offsets.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active
open LambertDigits.Arithmetic.Model

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active large-prime support in the source prefix. -/
def largeActivePrimes (w : ℕ → ℕ) (upper : ℝ) (V : ℕ) : Finset ℕ :=
  V.primesLE.filter (fun p : ℕ => upper < (p : ℝ) ∧ w p ≠ 0)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual local active large-prime count. -/
def activeLargePrimeCount (w : ℕ → ℕ) (upper : ℝ) (n t : ℕ) : ℕ :=
  ((n+t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ) ∧ w p ≠ 0)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), inactive prime values disappear exactly from the actual weighted remainder. -/
theorem weightedLargePrimeCountActiveLe (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (upper : ℝ) (n t : ℕ) :
    LambertDigits.Additive.weightedLargePrimeCount w upper n t ≤ C * activeLargePrimeCount w upper n t := by
  have heq : LambertDigits.Additive.weightedLargePrimeCount w upper n t =
      ∑ p ∈ (n+t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ) ∧ w p ≠ 0), w p := by
    unfold LambertDigits.Additive.weightedLargePrimeCount
    rw [← Finset.sum_filter_ne_zero]
    simp only [Finset.filter_filter]
  rw [heq]
  calc
    _ ≤ ∑ _p ∈ (n+t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ) ∧ w p ≠ 0), C := by
      apply Finset.sum_le_sum
      intro p hp
      exact hC p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    _ = _ := by simp [activeLargePrimeCount,Nat.mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), weighted cap failure implies failure of the actual active count cap. -/
theorem weightedPrimeCapFailureActive (w : ℕ → ℕ) (C cap : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (upper : ℝ) (n t : ℕ)
    (hfail : C*cap < LambertDigits.Additive.weightedLargePrimeCount w upper n t) :
    cap < activeLargePrimeCount w upper n t := by
  by_contra hn
  exact (not_lt_of_ge ((weightedLargePrimeCountActiveLe w C hC upper n t).trans
    (Nat.mul_le_mul_left C (le_of_not_gt hn)))) hfail

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the local active count equals the literal divisibility sum over the actual source prefix. -/
theorem activeLargePrimeCountEqSum (w : ℕ → ℕ) (upper : ℝ) {n t V : ℕ}
    (hn : 0 < n+t) (hV : n+t ≤ V) :
    (activeLargePrimeCount w upper n t : ℝ) =
      ∑ p ∈ largeActivePrimes w upper V, if p ∣ n+t then (1 : ℝ) else 0 := by
  have hset : (n+t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ) ∧ w p ≠ 0) =
      (largeActivePrimes w upper V).filter (fun p => p ∣ n+t) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primeFactors,largeActivePrimes,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp,hpd,_hn⟩,hupper,hactive⟩
      exact ⟨⟨⟨(Nat.le_of_dvd hn hpd).trans hV,hp⟩,hupper,hactive⟩,hpd⟩
    · rintro ⟨⟨⟨_hpV,hp⟩,hupper,hactive⟩,hpd⟩
      exact ⟨⟨hp,hpd,hn.ne'⟩,hupper,hactive⟩
  rw [activeLargePrimeCount,hset,Finset.natCast_card_filter]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the positive-prefix first moment uses only the actual active reciprocal tail. -/
theorem prefixActiveLargePrimeMean (w : ℕ → ℕ) (upper : ℝ) (V : ℕ) :
    (∑ n ∈ Finset.Icc 1 V, (activeLargePrimeCount w upper n 0 : ℝ)) ≤
      (V : ℝ) * ∑ p ∈ largeActivePrimes w upper V, (p : ℝ)⁻¹ := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 V, ∑ p ∈ largeActivePrimes w upper V,
        if p ∣ n then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      simpa only [Nat.add_zero] using activeLargePrimeCountEqSum w upper
        (n := n) (t := 0) (by have := (Finset.mem_Icc.mp hn).1; omega)
        (by simpa only [Nat.add_zero] using (Finset.mem_Icc.mp hn).2)
    _ = ∑ p ∈ largeActivePrimes w upper V, ∑ n ∈ Finset.Icc 1 V,
        if p ∣ n then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ p ∈ largeActivePrimes w upper V, (V : ℝ) / p := by
      apply Finset.sum_le_sum
      intro p hp
      exact prefix_divisibility_indicator_le V
        (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
    _ = _ := by simp only [div_eq_mul_inv,Finset.mul_sum]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a local active count has the claimed first moment on any weighted actual source set. -/
theorem weightedActiveLargePrimeMean (w : ℕ → ℕ) (upper : ℝ)
    (S : Finset ℕ) (weight : ℕ → ℝ) (t V : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) (hw : ∀ n ∈ S, 0 ≤ weight n ∧ weight n ≤ β)
    (hS : ∀ n ∈ S, 1 ≤ n+t ∧ n+t ≤ V) :
    (∑ n ∈ S, weight n * (activeLargePrimeCount w upper n t : ℝ)) ≤
      β * V * ∑ p ∈ largeActivePrimes w upper V, (p : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ n ∈ S, β * (activeLargePrimeCount w upper n t : ℝ) :=
      Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hw n hn).2 (Nat.cast_nonneg _)
    _ = β * ∑ n ∈ S, (activeLargePrimeCount w upper n t : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ β * ∑ n ∈ Finset.Icc 1 V, (activeLargePrimeCount w upper n 0 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hβ
      simpa only [activeLargePrimeCount,Nat.add_zero] using
        sum_shifted_le_prefix S t V
          (fun n => (((n.primeFactors.filter (fun p : ℕ => upper < (p : ℝ) ∧ w p ≠ 0)).card) : ℝ))
          hS (fun n => Nat.cast_nonneg _)
    _ ≤ β * ((V : ℝ) * ∑ p ∈ largeActivePrimes w upper V, (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (prefixActiveLargePrimeMean w upper V) hβ
    _ = _ := by ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), per-offset first moment on the literal two-stage AP source, with no union factor. -/
theorem sampleActiveLargePrimeMean (w : ℕ → ℕ) (upper : ℝ) {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N) (t : ℕ) (ht : (t : ℝ) ≤ N) :
    (∑ n ∈ sample N, pointMass N Q n * (activeLargePrimeCount w upper n t : ℝ)) ≤
      6 * ∑ p ∈ largeActivePrimes w upper ⌊3*N⌋₊, (p : ℝ)⁻¹ := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hN0 : 0 < N := by linarith
  have hs : ∀ n ∈ sample N, 1 ≤ n+t ∧ n+t ≤ ⌊3*N⌋₊ := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    refine ⟨by omega,?_⟩
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 3*N)).mpr
    have hnup : (n : ℝ) ≤ 2*N :=
      (by exact_mod_cast hn'.2 : (n : ℝ) ≤ (⌊2*N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    push_cast
    linarith
  have h := weightedActiveLargePrimeMean w upper (sample N) (pointMass N Q) t ⌊3*N⌋₊
    (β := 2/N) (by positivity)
    (fun n _ => ⟨point_mass_nonneg N Q n,point_mass_le_two_div hQ hN⟩) hs
  have hcoef : (2/N) * (⌊3*N⌋₊ : ℝ) ≤ 6 := by
    calc
      _ ≤ (2/N) * (3*N) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 3*N)) (by positivity)
      _ = 6 := by field_simp; ring
  exact h.trans (mul_le_mul_of_nonneg_right hcoef
    (Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), Markov's inequality for the actual weighted large-prime remainder at one offset. -/
theorem sampleWeightedPrimeCapMass (w : ℕ → ℕ) (C cap : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hcap : 0 < cap)
    (upper : ℝ) {N : ℝ} {Q : ℕ} (hQ : 0 < Q) (hN : 4*(Q : ℝ) ≤ N)
    (t : ℕ) (ht : (t : ℝ) ≤ N) :
    (∑ n ∈ sample N, pointMass N Q n *
      if C*cap < LambertDigits.Additive.weightedLargePrimeCount w upper n t then (1 : ℝ) else 0) ≤
      (6 * ∑ p ∈ largeActivePrimes w upper ⌊3*N⌋₊, (p : ℝ)⁻¹) / cap := by
  have hcapR : (0 : ℝ) < cap := by exact_mod_cast hcap
  calc
    _ ≤ ∑ n ∈ sample N, pointMass N Q n *
        ((activeLargePrimeCount w upper n t : ℝ) / cap) := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (point_mass_nonneg N Q n)
      split_ifs with hfail
      · have hcount := weightedPrimeCapFailureActive w C cap hC upper n t hfail
        apply (le_div_iff₀ hcapR).mpr
        simp only [one_mul]
        exact_mod_cast hcount.le
      · positivity
    _ = (∑ n ∈ sample N, pointMass N Q n * (activeLargePrimeCount w upper n t : ℝ)) / cap := by
      simp only [Finset.sum_div,mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right (sampleActiveLargePrimeMean w upper hQ hN t ht) hcapR.le

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.weightedPrimeCapFailureActive
#print axioms LambertDigits.Additive.Active.sampleActiveLargePrimeMean
#print axioms LambertDigits.Additive.Active.sampleWeightedPrimeCapMass
