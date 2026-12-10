import LambertDigits.Probability.BlockCountermodel
import LambertDigits.Probability.ThinWindowCountermodel
import LambertDigits.Probability.PermutationSquares
import LambertDigits.Probability.HarmonicBound

/-! Exact conditional square balances of both permutation counterexamples. -/
noncomputable section
open scoped BigOperators Classical
namespace LambertDigits.Probability

/-- The m cell copies multiply S₂ by exactly m. -/
theorem block_countermodel_s2 {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (blockCountermodel q m hq).S2 = (m : ℝ) * harmonicSum q := by
  rw [show (blockCountermodel q m hq).S2 =
      rawS2 (permutationLaw q).mass (fun _ => blockList q m) from
    block_field_s2 (permutationLaw q) hq hm]
  exact permutation_raw_s2 m (fun _ => blockList q m)
    (fun _ z => block_list_card q m z)
    (fun _ z z' hzz => block_list_disjoint z z' hzz)

/-- The normalized square error does not depend on the number of identical copies. -/
theorem block_countermodel_s2_normalized {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (blockCountermodel q m hq).S2 / (q * m : ℕ) = harmonicSum q / (q : ℝ) := by
  rw [block_countermodel_s2 hq hm]
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

/-- The affine list contains exactly one cell in each of the q rows. -/
theorem thin_window_s2 (q : ℕ) [Fact q.Prime] :
    (thinWindowField q).S2 = (q : ℝ) * harmonicSum q := by
  rw [show (thinWindowField q).S2 =
      rawS2 (permutationLaw q).mass (affineList q) from
    affine_field_s2 q (permutationLaw q)]
  exact permutation_raw_s2 q (affineList q) (affine_list_card q)
    (fun i z z' hzz => affine_list_disjoint q i hzz)

theorem thin_window_s2_normalized (q : ℕ) [Fact q.Prime] :
    (thinWindowField q).S2 / (q * q : ℕ) = harmonicSum q / (q : ℝ) := by
  rw [thin_window_s2 q]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  push_cast
  field_simp

#print axioms block_countermodel_s2
#print axioms thin_window_s2
end LambertDigits.Probability
