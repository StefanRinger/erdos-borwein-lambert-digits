import LambertDigits.Thin.SparseSample

/-!
# The lower bound for the sum of the three exceptional proportions

The probability used is the explicit finite conditional mean from
`SparseMean`. The event argument retains throughout the dependence of
the σ set on the N already determined.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- Exactly the three event proportions from the construction in Lemma.
-/
def sparseBadProbabilitySum (c : ℕ → ℤ) (b M z T L₁ L₂ : ℕ) : ℝ :=
  sparseProbability b M z T (fun N _ => sparseBadOne c M L₁ L₂ N) +
  sparseProbability b M z T (fun N _ => sparseBadTwo c M b N) +
  sparseProbability b M z T (fun _ N' => sparseBadThree c M L₁ L₂ N')

/-- The ordinary union bound remains valid under the prescribed
conditional order of the finite means. -/
theorem sparseProbability_bad_union_le_sum (c : ℕ → ℤ) (b M z T L₁ L₂ : ℕ) :
    sparseProbability b M z T (fun N N' => sparseBadOne c M L₁ L₂ N ∨
      sparseBadTwo c M b N ∨ sparseBadThree c M L₁ L₂ N') ≤
        sparseBadProbabilitySum c b M z T L₁ L₂ := by
  calc
    _ ≤ sparseMean b M z T (fun N N' =>
        ((if sparseBadOne c M L₁ L₂ N then (1 : ℝ) else 0) +
          (if sparseBadTwo c M b N then (1 : ℝ) else 0)) +
          (if sparseBadThree c M L₁ L₂ N' then (1 : ℝ) else 0)) := by
      apply sparseMean_mono
      intro N N'
      by_cases h₁ : sparseBadOne c M L₁ L₂ N <;>
        by_cases h₂ : sparseBadTwo c M b N <;>
        by_cases h₃ : sparseBadThree c M L₁ L₂ N' <;> simp [h₁, h₂, h₃]
    _ = _ := by simp only [sparseBadProbabilitySum, sparseProbability, sparseMean_add]

/-- Every admissible choice lies in at least one bad event, so the
sum of their three actual proportions is at least one. -/
theorem one_le_sparseBadProbabilitySum (c : ℕ → ℤ) {b M z T L₁ L₂ : ℕ}
    (hM : 0 < M) (hT : 0 < T)
    (hcover : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          sparseBadOne c M L₁ L₂ (sparseInitialPosition b M z w) ∨
          sparseBadTwo c M b (sparseInitialPosition b M z w) ∨
          sparseBadThree c M L₁ L₂
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    1 ≤ sparseBadProbabilitySum c b M z T L₁ L₂ := by
  have hge : 1 ≤ sparseProbability b M z T (fun N N' =>
      sparseBadOne c M L₁ L₂ N ∨ sparseBadTwo c M b N ∨ sparseBadThree c M L₁ L₂ N') := by
    by_contra h
    obtain ⟨w, hw, σ, hσ, t', ht', hgood⟩ := exists_sparse_good_of_probability_lt_one hM hT
      (fun w _ => allowedSigma_nonempty hM z (sparseInitialPosition b M z w)) _ (lt_of_not_ge h)
    exact hgood (hcover w hw σ hσ t' ht')
  exact hge.trans (sparseProbability_bad_union_le_sum c b M z T L₁ L₂)

def residualBadProbabilitySum (B q : ℕ) (c : ℕ → ℤ) (K : ℕ) : ℝ :=
  let b := residualMinimum c K
  let M := supportLcm c K
  let z := sparseSmallPrimeCutoff b
  let T := sparseSampleLength b M (smallPrimeProduct z)
  sparseBadProbabilitySum c b M z T
    (residualFirstLength B q c K) (residualSecondLength B q c K)

/-- The concrete lower half of the final contradiction in Lemma.
-/
theorem eventually_one_le_residualBadProbabilitySum {B q : ℕ}
    (hB : 2 ≤ B) (hq : 1 ≤ q) {c : ℕ → ℤ} (hc : IsThin c)
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) (r : ℤ)
    (hx : lambertSeries B c = (r : ℝ) / q) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ residualBadProbabilitySum B q c K := by
  filter_upwards [eventually_residual_three_events_cover hB hq hc hinf hS r hx] with K hK
  have hT : 0 < sparseSampleLength (residualMinimum c K) (supportLcm c K)
      (smallPrimeProduct (sparseSmallPrimeCutoff (residualMinimum c K))) := by
    unfold sparseSampleLength sparseScale
    exact pow_pos (mul_pos (mul_pos (mul_pos (by norm_num) (residualMinimum_pos hinf K))
      (supportLcm_pos c K)) (smallPrimeProduct_pos _)) _
  exact one_le_sparseBadProbabilitySum c (supportLcm_pos c K) hT hK

#print axioms one_le_sparseBadProbabilitySum
#print axioms eventually_one_le_residualBadProbabilitySum

end LambertDigits.Thin
