import LambertDigits.Profiles.Adaptive.AdaptiveRemainderAPFinite
import LambertDigits.Profiles.Adaptive.SampleEvents
import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic

/-! # An elementary two-site squarefree sieve in a fixed progression -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Averages LambertDigits.Profiles.Adaptive LambertDigits.Profiles.Adaptive.Adaptive LambertDigits.Foundations.Entropy

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:single-gap (Corollary 4.7), the true finite union
of two-site square divisibility events in one fixed arithmetic progression. -/
theorem progressionSquareUnionBound {N : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (hN : 2*(Q : ℝ) ≤ N) (s : Fin Q) (P : Finset ℕ)
    (hpos : ∀ p ∈ P, 0 < p) (hcop : ∀ p ∈ P, Nat.Coprime Q p) :
    sampleEvent (naturalAPSample N Q s hQ hN)
      (fun n => ∃ p ∈ P, p^2 ∣ n ∨ p^2 ∣ n+1) ≤
        2*(∑ p ∈ P, (1 : ℝ)/(p : ℝ)^2) + 4*(Q : ℝ)*(P.card : ℝ)/N := by
  let S := naturalAPSample N Q s hQ hN
  calc
    _ ≤ ∑ p ∈ P, sampleEvent S (fun n => p^2 ∣ n ∨ p^2 ∣ n+1) :=
      sampleEventFiniteUnion S P _
    _ ≤ ∑ p ∈ P, (2/(p : ℝ)^2 + 4*(Q : ℝ)/N) := by
      apply sum_le_sum
      intro p hp
      have hzero := progressionDivisorMeanLe hQ hN (pow_pos (hpos p hp) 2)
        ((hcop p hp).pow_right 2) s 0
      have hone := progressionDivisorMeanLe hQ hN (pow_pos (hpos p hp) 2)
        ((hcop p hp).pow_right 2) s 1
      have hz : sampleEvent S (fun n => p^2 ∣ n) ≤ 1/(p : ℝ)^2+2*(Q : ℝ)/N := by
        have he : sampleEvent S (fun n => p^2 ∣ n) =
            S.mean (fun n => if p^2 ∣ n+0 then (1 : ℝ) else 0) := by
          unfold sampleEvent
          apply S.mean_congr
          intro n hn
          simp only [Nat.add_zero] <;> congr
        rw [he]
        simpa only [S, Nat.cast_pow] using hzero
      have ho : sampleEvent S (fun n => p^2 ∣ n+1) ≤ 1/(p : ℝ)^2+2*(Q : ℝ)/N := by
        have he : sampleEvent S (fun n => p^2 ∣ n+1) =
            S.mean (fun n => if p^2 ∣ n+1 then (1 : ℝ) else 0) := by
          unfold sampleEvent
          apply S.mean_congr
          intro n hn
          congr
        rw [he]
        simpa only [S, Nat.cast_pow] using hone
      exact (sampleEventOr S _ _).trans ((add_le_add hz ho).trans_eq (by ring))
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      simp only [one_mul]
      ring

/-- Paper: cor:single-gap (Corollary 4.7), two bad square events
at primes at least five have total limiting union budget at most one half. -/
theorem primeSquareTailBudget (K : ℕ) :
    2*(∑ p ∈ K.primesLE.filter (fun p => 4 < p), (1 : ℝ)/(p : ℝ)^2) ≤ 1/2 := by
  have h := LambertDigits.Resonance.ZeroBlocks.supportLargeSquareMass_le (N := K) (by decide : 0 < (4 : ℕ))
  norm_num at h
  simp only [one_div]
  linarith

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.progressionSquareUnionBound
#print axioms LambertDigits.Pairs.FixedGap.primeSquareTailBudget
