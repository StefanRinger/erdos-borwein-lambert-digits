import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One common threshold for all count atoms

Pointwise atom convergence, a probability limit, and control of the finite
total masses imply uniform convergence over the entire countable alphabet.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Additive

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), finite atoms plus the
remaining probability mass give one threshold independent of the atom. -/
theorem uniformAtomsOfPointwise {ι : Type*} {l : Filter ι}
    (a : ι → ℕ → ℝ) (total : ι → ℝ) (p : ℕ → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp : HasSum p 1)
    (ha0 : ∀ᶠ X in l, ∀ k, 0 ≤ a X k)
    (hmass : ∀ᶠ X in l, ∀ s : Finset ℕ, ∑ k ∈ s, a X k ≤ total X)
    (htotal : Tendsto total l (𝓝 1))
    (hpoint : ∀ k, Tendsto (fun X => a X k) l (𝓝 (p k)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in l, ∀ k, |a X k - p k| < ε := by
  obtain ⟨N, hN⟩ :=
    (hp.tendsto_sum_nat.eventually
      (lt_mem_nhds (show 1 - ε / 4 < (1 : ℝ) by linarith))).exists
  have hsum : Tendsto (fun X => ∑ k ∈ range N, a X k) l
      (𝓝 (∑ k ∈ range N, p k)) :=
    tendsto_finsetSum (range N) (fun k _ => hpoint k)
  have hfinite : ∀ᶠ X in l, ∀ k ∈ range N, |a X k - p k| < ε := by
    apply (eventually_all_finset (range N)).mpr
    intro k _
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hpoint k)) ε hε
  filter_upwards [ha0, hmass, hfinite,
    hsum.eventually (lt_mem_nhds
      (show (∑ k ∈ range N, p k) - ε / 4 < ∑ k ∈ range N, p k by linarith)),
    htotal.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε / 4 by linarith))]
      with X hnonneg hmassX hfiniteX hsumX htotalX
  intro k
  by_cases hk : k ∈ range N
  · exact hfiniteX k hk
  · have ha : a X k + ∑ j ∈ range N, a X j ≤ total X := by
      simpa only [sum_insert hk] using hmassX (insert k (range N))
    have hpp : p k + ∑ j ∈ range N, p j ≤ 1 := by
      simpa only [sum_insert hk] using
        sum_le_hasSum (insert k (range N)) (fun j _ => hp0 j) hp
    apply abs_lt.mpr
    constructor <;> linarith [hnonneg k, hp0 k]

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), the total mass of the
limiting Poisson(1) distribution is exactly one. -/
theorem poissonUnitMassHasSum :
    HasSum (fun k : ℕ => Real.exp (-1) / (Nat.factorial k : ℝ)) 1 := by
  simpa only [NNReal.coe_one, one_pow, mul_one] using
    ProbabilityTheory.hasSum_one_poissonMeasure (1 : ℝ≥0)

/-- Paper: thm:additive-shift (Theorem 4.1(ii)), disjoint atoms cannot
carry more mass than the actual finite sample. -/
theorem finiteCountAtomMass (S T : Finset ℕ) (H : ℕ → ℕ) :
    (∑ k ∈ T, ((S.filter (fun m => H m = k)).card : ℝ)) ≤ S.card := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    (∑ m ∈ S, ∑ k ∈ T, if H m = k then (1 : ℝ) else 0) ≤
        ∑ _m ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro m _
      by_cases hm : H m ∈ T <;> simp [eq_comm, hm]
    _ = S.card := by simp

end LambertDigits.Additive

#print axioms LambertDigits.Additive.uniformAtomsOfPointwise
#print axioms LambertDigits.Additive.poissonUnitMassHasSum
#print axioms LambertDigits.Additive.finiteCountAtomMass
