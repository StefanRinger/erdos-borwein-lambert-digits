
import LambertDigits.Applications.Extensions.OddDivisors

/-!
# Exact odd-divisor Lambert difference

Zero-padding along the doubling injection is an exact reindexing of the
positive-index series.  The odd-divisor coefficient identity
then gives the literal difference EB(beta)-EB(beta^2).
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Pisot.Transfer

def evenCoefficientLift (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  if 2 ∣ n then u (n / 2) else 0

/-- Exact reindexing; this identity itself does not require convergence
because the omitted terms are zero and doubling is injective. -/
theorem betaSeries_evenCoefficientLift (β : ℝ) (u : ℕ → ℤ) :
    LambertDigits.Pisot.Geometry.betaSeries β (evenCoefficientLift u) =
      LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) u := by
  classical
  let d : ℕ+ → ℕ+ := fun n => ⟨2 * (n : ℕ), by have := n.pos; omega⟩
  let F : ℕ+ → ℝ := fun n => (evenCoefficientLift u (n : ℕ) : ℝ) / β ^ (n : ℕ)
  have hd : Function.Injective d := by
    intro m n h
    apply Subtype.ext
    change (m : ℕ) = (n : ℕ)
    have hv := congrArg (fun z : ℕ+ => (z : ℕ)) h
    change 2 * (m : ℕ) = 2 * (n : ℕ) at hv
    omega
  have hs : Function.support F ⊆ Set.range d := by
    intro n hn
    change F n ≠ 0 at hn
    have hdiv : 2 ∣ (n : ℕ) := by
      by_contra hnot
      exact hn (by simp [F, evenCoefficientLift, hnot])
    have hpos : 0 < (n : ℕ) / 2 :=
      Nat.div_pos (Nat.le_of_dvd n.pos hdiv) (by norm_num)
    refine ⟨⟨(n : ℕ) / 2, hpos⟩, ?_⟩
    apply Subtype.ext
    exact Nat.mul_div_cancel' hdiv
  have hterm (n : ℕ+) : F (d n) = (u (n : ℕ) : ℝ) / (β ^ 2) ^ (n : ℕ) := by
    have hdiv : 2 ∣ 2 * (n : ℕ) := ⟨n, rfl⟩
    have hhalf : 2 * (n : ℕ) / 2 = (n : ℕ) := by omega
    change ((if 2 ∣ 2 * (n : ℕ) then u (2 * (n : ℕ) / 2) else 0 : ℤ) : ℝ) /
      β ^ (2 * (n : ℕ)) = (u (n : ℕ) : ℝ) / (β ^ 2) ^ (n : ℕ)
    rw [if_pos hdiv, hhalf, pow_mul]
  calc
    LambertDigits.Pisot.Geometry.betaSeries β (evenCoefficientLift u) = ∑' n : ℕ+, F n := rfl
    _ = ∑' n : ℕ+, F (d n) := (hd.tsum_eq hs).symm
    _ = LambertDigits.Pisot.Geometry.betaSeries (β ^ 2) u := tsum_congr hterm

theorem evenCoefficientLift_tau_abs_le (n : ℕ) :
    |(evenCoefficientLift LambertDigits.Resonance.ZeroBlocks.tauCoefficients n : ℝ)| ≤ (n : ℝ) := by
  classical
  unfold evenCoefficientLift
  split_ifs with h2
  · simp only [LambertDigits.Resonance.ZeroBlocks.tauCoefficients, LambertDigits.Digits.Foundation.BinaryObstruction.tau,
      Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast (Nat.card_divisors_le_self (n / 2)).trans (Nat.div_le_self n 2)
  · simp

/-- The literal identity required by the quadratic reciprocal application. -/
theorem betaSeries_oddDivisorSum_eq_lambertDifference {β : ℝ} (hβ : 1 < β) :
    LambertDigits.Pisot.Geometry.betaSeries β oddDivisorSum =
      erdosBorweinBeta β - erdosBorweinBeta (β ^ 2) := by
  have hodd := (hasSum_betaSeries_oddDivisorSum hβ).summable
  have heven := LambertDigits.Pisot.Geometry.summable_betaSeries_of_linear_bound (C := 1) hβ
    (u := evenCoefficientLift LambertDigits.Resonance.ZeroBlocks.tauCoefficients)
    (fun n _ => by simpa only [one_mul] using evenCoefficientLift_tau_abs_le n)
  have hsum : LambertDigits.Pisot.Geometry.betaSeries β oddDivisorSum +
      LambertDigits.Pisot.Geometry.betaSeries β (evenCoefficientLift LambertDigits.Resonance.ZeroBlocks.tauCoefficients) =
        LambertDigits.Pisot.Geometry.betaSeries β LambertDigits.Resonance.ZeroBlocks.tauCoefficients := by
    simp only [LambertDigits.Pisot.Geometry.betaSeries_eq_tsum_succ]
    rw [← hodd.tsum_add heven]
    apply tsum_congr
    intro n
    rw [← add_div, ← Int.cast_add]
    exact congrArg (fun z : ℤ => (z : ℝ) / β ^ (n + 1))
      (oddDivisorSum_add_even_tau (n + 1))
  have hβ2 : 1 < β ^ 2 := one_lt_pow₀ hβ (by norm_num : (2 : ℕ) ≠ 0)
  rw [betaSeries_evenCoefficientLift, betaSeries_tau_eq_erdosBorweinBeta hβ,
    betaSeries_tau_eq_erdosBorweinBeta hβ2] at hsum
  exact eq_sub_iff_add_eq.mpr hsum

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.betaSeries_evenCoefficientLift
#print axioms LambertDigits.Pisot.Transfer.betaSeries_oddDivisorSum_eq_lambertDifference
