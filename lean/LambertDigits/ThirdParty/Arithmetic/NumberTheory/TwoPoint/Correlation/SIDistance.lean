/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIBasic
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Halasz.HalaszDistanceCutoff

/-! # Quantitative distance comparisons for the correlation argument -/

namespace LambertDigits.Correlation.Construction

open Finset
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped BigOperators ComplexConjugate

noncomputable section

/-- When n≤N≤n⁵, deleting the primes above n costs only an absolute
constant, uniformly over factors bounded by one and all twists. -/
theorem squaredDistance_cutoff_loss_five : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f g : ℕ → ℂ), OneBounded f → OneBounded g →
    ∀ (n N : ℕ), 2 ≤ n → n ≤ N → N ≤ n ^ 5 →
      squaredDistance f g N ≤ squaredDistance f g n + K := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  let K := 2 * (Real.log 5 + 2 * |C|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro f g hf hg n N hn hnN hNpow
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hln : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlNn : Real.log (N : ℝ) ≤ 5 * Real.log (n : ℝ) := by
    have h := Real.log_le_log hN0
      (show (N : ℝ) ≤ (n : ℝ) ^ 5 by exact_mod_cast hNpow)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hll : Real.log (Real.log (N : ℝ)) -
      Real.log (Real.log (n : ℝ)) ≤ Real.log 5 := by
    have h := Real.log_le_log hlN hlNn
    rw [Real.log_mul (by norm_num) hln.ne'] at h
    linarith
  have hmN := hC (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega))
  have hmn := hC (n : ℝ) (by exact_mod_cast hn)
  rw [mrt_sievePrimesUpTo_nat] at hmN hmn
  have hmass : (∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
      (∑ p ∈ primesUpTo n, (1 : ℝ) / p) ≤ Real.log 5 + 2 * |C| := by
    have ha := (abs_le.mp hmN).2
    have hb := (abs_le.mp hmn).1
    linarith [le_abs_self C]
  let P := primesUpTo N \ primesUpTo n
  have hsub := halasz_prime_cutoff_subset hnN
  have hterm (p : ℕ) (hp : p ∈ P) :
      (1 - (f p * conj (g p)).re) / (p : ℝ) ≤ 2 * (1 / (p : ℝ)) := by
    have hprime : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have hnrm : ‖f p * conj (g p)‖ ≤ 1 := by
      calc
        ‖f p * conj (g p)‖ = ‖f p‖ * ‖g p‖ := by simp
        _ ≤ 1 * 1 := mul_le_mul (hf p hprime.pos) (hg p hprime.pos)
          (norm_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hnrm)
    have hnum : 1 - (f p * conj (g p)).re ≤ 2 := by linarith
    simpa only [mul_one_div] using
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg p)
  have hs := sum_le_sum (fun p hp => hterm p hp)
  rw [← mul_sum] at hs
  have heDist := sum_sdiff hsub
    (f := fun p : ℕ => (1 - (f p * conj (g p)).re) / (p : ℝ))
  have heMass := sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / p)
  change (∑ p ∈ P, (1 - (f p * conj (g p)).re) / (p : ℝ)) +
    squaredDistance f g n = squaredDistance f g N at heDist
  change (∑ p ∈ P, (1 : ℝ) / p) + (∑ p ∈ primesUpTo n, (1 : ℝ) / p) =
    (∑ p ∈ primesUpTo N, (1 : ℝ) / p) at heMass
  dsimp [K]
  linarith

/-- Pointwise form of the distance condition (D). It avoids an infimum
and makes the direction under restricted moduli and heights explicit. -/
def UniformDistance (g : ℕ → ℂ) (N : ℕ) (Q M : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Q →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (N : ℝ) →
      M ≤ squaredDistance g (characterTwist χ t) N

/-- Restricting the parameter range preserves a lower distance bound.
This is the required direction for the infimum. -/
theorem uniformDistance_mono_modulus {g : ℕ → ℂ} {N : ℕ} {Q Q' M : ℝ}
    (h : UniformDistance g N Q M) (hQ : Q' ≤ Q) :
    UniformDistance g N Q' M := by
  intro q hq hqQ χ t ht
  exact h q hq (hqQ.trans hQ) χ t ht

/-- Equal prime values up to N give equal distances at cutoff N. -/
theorem squaredDistance_congr_prime_values (f b g : ℕ → ℂ) (N : ℕ)
    (heq : ∀ p, p.Prime → p ≤ N → b p = f p) :
    squaredDistance b g N = squaredDistance f g N := by
  unfold squaredDistance
  apply sum_congr rfl
  intro p hp
  rw [heq p (mem_filter.mp hp).2
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1))]

/-- The finite modification of prime values requires agreement only
inside its cutoff. Values outside are replaced in the proof. -/
theorem squaredDistance_finite_prime_change_local (f b g : ℕ → ℂ) (N : ℕ)
    (P : Finset ℕ) (hf : OneBounded f) (hb : OneBounded b) (hg : OneBounded g)
    (heq : ∀ p, p.Prime → p ≤ N → p ∉ P → b p = f p) :
    |squaredDistance b g N - squaredDistance f g N| ≤
      2 * ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  let b' : ℕ → ℂ := fun n => if n ≤ N then b n else f n
  have hb' : OneBounded b' := by
    intro n hn
    dsimp [b']
    split_ifs
    · exact hb n hn
    · exact hf n hn
  have heq' : ∀ p, p.Prime → p ∉ P → b' p = f p := by
    intro p hp hP
    dsimp [b']
    split_ifs with hN
    · exact heq p hp hN hP
    · rfl
  have hh := squaredDistance_finite_prime_change f b' g N P hf hb' hg heq'
  have he : squaredDistance b' g N = squaredDistance b g N := by
    apply squaredDistance_congr_prime_values b b' g N
    intro p _ hp
    exact if_pos hp
  simpa only [he] using hh

/-- Exact quantitative comparison with the short-interval theorem:
prime-value changes, truncation, and range restriction contribute
separately to an explicit total loss. -/
theorem uniformDistance_to_mrt_primeChange : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (g f : ℕ → ℂ), OneBounded g → OneBounded f →
    ∀ (P : Finset ℕ) (N Z D : ℕ) (Q M : ℝ),
      (∀ p, p.Prime → p ≤ N → p ∉ P → f p = g p) →
      2 ≤ Z → Z ≤ N → N ≤ Z ^ 5 → mrtModulusCutoff Z D ≤ Q →
      UniformDistance g N Q M →
      MRTDistanceLowerBound f Z D
        (M - 2 * (∑ p ∈ P, (1 : ℝ) / p) - K) := by
  obtain ⟨K, hK, hcut⟩ := squaredDistance_cutoff_loss_five
  refine ⟨K, hK, ?_⟩
  intro g f hg hf P N Z D Q M heq hZ hZN hNpow hQ hdist q hq hqQ χ t ht
  have htwist : OneBounded (characterTwist χ t) := by
    intro n _
    exact characterTwist_norm_le_one χ t n
  have htN : |t| ≤ (N : ℝ) := ht.trans (by exact_mod_cast hZN)
  have horiginal := hdist q hq (hqQ.trans hQ) χ t htN
  have hchange := squaredDistance_finite_prime_change_local g f (characterTwist χ t) N P
    hg hf htwist heq
  have htruncate := hcut f (characterTwist χ t) hf htwist Z N hZ hZN hNpow
  have hchange' := (abs_le.mp hchange).1
  linarith

/-- The correlation-interface hypothesis is exactly a pointwise lower
bound at the integer cutoff whenever the required ranges are included. -/
theorem uniformDistance_of_distQ {g : ℕ → ℂ} {R Q M : ℝ}
    (hR : 0 ≤ R)
    (hd : ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ R →
        M ≤ LambertDigits.Correlation.Interface.distQ g χ t R) :
    UniformDistance g ⌊R⌋₊ Q M := by
  intro q hq hqQ χ t ht
  have h := hd q hq hqQ χ t (ht.trans (Nat.floor_le hR))
  simpa only [distQ_eq_squaredDistance] using h

end
end LambertDigits.Correlation.Construction
