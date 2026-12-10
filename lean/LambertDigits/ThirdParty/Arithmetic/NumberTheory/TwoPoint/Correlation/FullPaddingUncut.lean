/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingFamily
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.FullPaddingScale
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.GraphPhases

/-! # Full padding: finite comparison after the graph bound without a cutoff

A finite specialization of
`LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.RetainedDeletionBridge`
from the same library (Apache-2.0).
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

lemma fullPadding_bounded_filter (Qsmall Qfull : Finset ℕ) (M : ℕ)
    (hQ : Qsmall ⊆ Qfull) (hprime : ∀ p ∈ Qfull, p.Prime) :
    (boundedPaddingDivisors Qfull M).filter (fun q => q.primeFactors ⊆ Qsmall) =
      boundedPaddingDivisors Qsmall M := by
  ext q
  simp only [boundedPaddingDivisors, mem_filter,
    fullPadding_retained_iff Qsmall Qfull hQ hprime q]
  tauto

/-- The selected uncut edge equals the edge on the filtered divisor range.
The internal prime supply and its weights no longer occur in this object. -/
lemma fullPadding_uncut_edge_filter (R : Finset ℕ) (keep : ℕ → Prop)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (d q : ℕ) (n m : ℤ) :
    uncutNumericalEdge R (fun d q => eligible d q ∧ keep q) h gate d q n m =
      uncutNumericalEdge (R.filter keep) eligible h gate d q n m := by
  simp only [uncutNumericalEdge, mem_filter, and_assoc, and_left_comm, and_comm]

/-- Exact filtering after the endpoint deletion step. No boundedness,
positivity or multiplicativity assumptions on the test functions are needed. -/
theorem fullPadding_uncut_prefix_filter {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (keep : ℕ → Prop) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N : ℕ) :
    untwistedUncutPrefix P R (fun d q => eligible d q ∧ keep q) h gate F G N =
      untwistedUncutPrefix P (R.filter keep) eligible h gate F G N := by
  unfold untwistedUncutPrefix
  congr 1
  unfold positivePrefix
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro d hd
  simp_rw [fullPadding_uncut_edge_filter]
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hnot
  simp only [uncutNumericalEdge, hnot, and_false, false_and, ite_false, mul_zero]

/-- The full internal supply disappears only from the uncut prefix.
Both divisor ranges keep exactly the same prime-factor degree cap M. -/
theorem fullPadding_uncut_prefix {J : ℕ} (P : Fin J → Finset ℕ)
    (Qsmall Qfull : Finset ℕ) (M : ℕ)
    (hQ : Qsmall ⊆ Qfull) (hprime : ∀ p ∈ Qfull, p.Prime)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (F G : ℤ → ℂ) (N : ℕ) :
    untwistedUncutPrefix P (boundedPaddingDivisors Qfull M)
        (fun d q => eligible d q ∧ q.primeFactors ⊆ Qsmall) h gate F G N =
      untwistedUncutPrefix P (boundedPaddingDivisors Qsmall M)
        eligible h gate F G N := by
  exact (fullPadding_uncut_prefix_filter P (boundedPaddingDivisors Qfull M)
    (fun q => q.primeFactors ⊆ Qsmall) eligible h gate F G N).trans
      (congrArg (fun R => untwistedUncutPrefix P R eligible h gate F G N) (by
        ext q
        simpa only [Finset.mem_filter] using
          (Finset.ext_iff.mp (fullPadding_bounded_filter Qsmall Qfull M hQ hprime) q)))

/-- Finite transfer of full-supply subfamily bounds to the smaller divisor
sum with arbitrary numerical phases. The factor eight is four for phases
and two for the retained-mass lower bound. This is not a graph theorem:
its full-supply subfamily hypothesis must be proved separately. -/
theorem fullPadding_phased_graph_transfer {J : ℕ} (bins : Finset ℤ)
    (P : Fin J → Finset ℕ) (Qsmall Qfull : Finset ℕ) (M : ℕ)
    (hQ : Qsmall ⊆ Qfull) (hprime : ∀ p ∈ Qfull, p.Prime)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ)
    (N : ℤ → ℕ) (v : ℤ → ℂ) (ξ : ℤ → ℕ → ℕ → ℂ)
    (V Ssmall Sfull B : ℝ) (hV : 0 < V)
    (hSsmall : 0 < Ssmall) (hSfull : 0 < Sfull) (hB : 0 ≤ B)
    (hsmall : paddingTiltNormalizer Qsmall * V / 2 ≤ Ssmall)
    (hfull : Sfull ≤ paddingTiltNormalizer Qfull * V)
    (hξ : ∀ i ∈ graphPhaseIndices bins P (boundedPaddingDivisors Qsmall M),
      ‖ξ i.1 i.2.1 i.2.2‖ ≤ 1)
    (hsub : ∀ t ⊆ graphPhaseIndices bins P (boundedPaddingDivisors Qsmall M),
      ‖∑ j ∈ bins, v j * untwistedUncutPrefix P (boundedPaddingDivisors Qfull M)
          (fun d q => graphSelectedEligible eligible t j d q ∧
            q.primeFactors ⊆ Qsmall) h gate F G (N j)‖ / Sfull ≤ B) :
    ‖∑ i ∈ graphPhaseIndices bins P (boundedPaddingDivisors Qsmall M),
        ξ i.1 i.2.1 i.2.2 *
          graphPhaseAtom (boundedPaddingDivisors Qsmall M) eligible h gate F G N v i‖ /
      Ssmall ≤ 8 * B * paddingTiltNormalizer (Qfull \ Qsmall) := by
  have hsubSmall (t : Finset GraphPairIndex)
      (ht : t ⊆ graphPhaseIndices bins P (boundedPaddingDivisors Qsmall M)) :
      ‖∑ j ∈ bins, v j * untwistedUncutPrefix P (boundedPaddingDivisors Qsmall M)
          (graphSelectedEligible eligible t j) h gate F G (N j)‖ / Sfull ≤ B := by
    simpa only [fullPadding_uncut_prefix P Qsmall Qfull M hQ hprime] using hsub t ht
  have hphase := graph_phases_of_subfamily_bounds bins P
    (boundedPaddingDivisors Qsmall M) eligible h gate F G N v ξ Sfull B
    hSfull.le hξ hsubSmall
  have hratio := fullPadding_mass_ratio Qsmall Qfull hQ V Ssmall Sfull hV hsmall hfull
  have htrans := fullPadding_graph_bound_transfer hSsmall hSfull
    (show 0 ≤ 4 * B by positivity) hphase hratio
  convert htrans using 1 <;> ring

end LambertDigits.Correlation.Construction
