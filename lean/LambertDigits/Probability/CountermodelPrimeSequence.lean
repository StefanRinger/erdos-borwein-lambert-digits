import LambertDigits.Probability.HarmonicBound
import Mathlib.Data.Nat.Prime.Infinite

/-! A common concrete unbounded prime sequence for the counterexamples. -/
noncomputable section
open scoped Topology
open Filter
namespace LambertDigits.Probability

/-- Choose in advance a prime at least n+2; no random selection is involved. -/
def countermodelPrime (n : ℕ) : ℕ := Classical.choose (Nat.exists_infinite_primes (n + 2))

theorem countermodel_prime_ge (n : ℕ) : n + 2 ≤ countermodelPrime n :=
  (Classical.choose_spec (Nat.exists_infinite_primes (n + 2))).1

theorem countermodel_prime_prime (n : ℕ) : (countermodelPrime n).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (n + 2))).2

instance countermodelPrimeFact (n : ℕ) : Fact (countermodelPrime n).Prime :=
  ⟨countermodel_prime_prime n⟩

theorem countermodel_prime_pos (n : ℕ) : 0 < countermodelPrime n :=
  (countermodel_prime_prime n).pos

theorem countermodel_prime_tendsto : Tendsto countermodelPrime atTop atTop := by
  apply tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (countermodel_prime_ge n))
  exact tendsto_id

theorem countermodel_prime_cast_tendsto :
    Tendsto (fun n => (countermodelPrime n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp countermodel_prime_tendsto

theorem countermodel_prime_inv_zero :
    Tendsto (fun n => 1 / (countermodelPrime n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp countermodel_prime_tendsto

theorem countermodel_prime_square_tendsto :
    Tendsto (fun n => countermodelPrime n * countermodelPrime n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_self (countermodelPrime n)) countermodel_prime_tendsto

#print axioms countermodel_prime_tendsto
end LambertDigits.Probability
