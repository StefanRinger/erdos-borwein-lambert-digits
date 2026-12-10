import LambertDigits.Profiles.Adaptive.PositiveTailMean
import LambertDigits.Profiles.Adaptive.PositiveTailGeometric
import LambertDigits.Profiles.Adaptive.AdaptiveReadSource

/-! # The real infinite tail on the adaptive arithmetic source -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTail
open LambertDigits.Averages
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), absolute convergence at every read.
-/
theorem shiftedSeriesSummable {f : ℕ → ℕ} (hf : IsFactorCount f)
    {ψ : ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C*(2 : ℝ)^h)
    {B : ℕ} (hB : 2 ≤ B) (m : ℕ) :
    Summable (fun j : ℕ => (ψ (f (m+j)) : ℝ)/(B : ℝ)^j) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.add_assoc] using Window.profileTailSeriesSummable hf hC hψ hB m

/-- Paper: prop:positive (Proposition F.32), the actual finite-source mean of the entire infinite tail.
-/
theorem actualProfileTailMeanBound {ι : Type*} (S : Sample ι) (m : ι → ℕ)
    {f : ℕ → ℕ} (hf : IsFactorCount f) {ψ : ℕ → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hψ : ∀ h : ℕ, |(ψ h : ℝ)| ≤ C * (2 : ℝ) ^ h)
    {B K J : ℕ} (hB : 2 ≤ B) (hKJ : K ≤ J)
    {Y : ℝ} (hY : 1 ≤ Y) (hJ : (J : ℝ) + 1 ≤ Y)
    (hm : ∀ i ∈ S.s, 1 ≤ m i ∧ (m i : ℝ) < 4 * Y + 1)
    (hmass : ∀ j n : ℕ, S.law (fun i => m i + j) n ≤ 2 / Y) :
    S.mean (fun i => |Window.profileTail B f ψ (m i) K|) ≤
      (10 * C * factorCountMeanConstant * (log (10 * Y)) ^ 2) / (B : ℝ) ^ K +
        C * (4 * Y + (J : ℝ) + 3) / (B : ℝ) ^ J := by
  have hA : 0 ≤ 4 * Y + 1 := by linarith
  have hM : 0 ≤ 10 * C * factorCountMeanConstant * (log (10 * Y)) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) factorCountMeanConstantPos.le)
      (sq_nonneg _)
  have hmain := twoRangeTailMean S
    (fun i j => (ψ (f (m i + j)) : ℝ)) hB hKJ hM hC hA
    (fun i _ => shiftedSeriesSummable hf hC hψ hB (m i))
    (by
      intro j _hj hjJ
      apply shiftedProfileMean S m j hf hC hψ hY
      · intro i hi
        have hmi := hm i hi
        have hjr : (j : ℝ) ≤ J := by exact_mod_cast hjJ
        constructor
        · omega
        · push_cast
          linarith
      · exact hmass j)
    (by
      intro j _hj
      calc
        _ ≤ S.mean (fun _ => C * (4 * Y + 1 + (j : ℝ))) := by
          apply S.mean_mono
          intro i hi
          have hmi := hm i hi
          have hpos : m i + j ≠ 0 := by omega
          have hsize : ((m i + j : ℕ) : ℝ) ≤ 4 * Y + 1 + j := by
            push_cast
            linarith
          exact (hψ _).trans ((mul_le_mul_of_nonneg_left (hf.twoPowLeIndex hpos) hC).trans
            (mul_le_mul_of_nonneg_left hsize hC))
        _ = _ := S.mean_const _)
  have hAeq : 4 * Y + 1 + (J : ℝ) + 2 = 4 * Y + (J : ℝ) + 3 := by ring
  simpa only [Window.profileTailEqualsSeries hf hC hψ hB, hAeq] using hmain

end LambertDigits.Profiles.Adaptive.PositiveTail
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.shiftedSeriesSummable
#print axioms LambertDigits.Profiles.Adaptive.PositiveTail.actualProfileTailMeanBound
