/- Module paths and namespaces were relocated; see PROVENANCE.md. -/



import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ComplexGraphUpper
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PartialCenteringSum
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.DirectedPhaseTests

namespace LambertDigits.Correlation.Construction

open Finset Filter
open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical

noncomputable section

abbrev GraphPairIndex := ℤ × (ℕ × ℕ)

def graphPhaseIndices {J : ℕ} (bins : Finset ℤ)
    (P : Fin J → Finset ℕ) (R : Finset ℕ) : Finset GraphPairIndex :=
  bins ×ˢ (primeTupleDivisors P ×ˢ R)

/-- A numerical pair without a cutoff, already averaged over the origin. -/
def graphPairAtom (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N d q : ℕ) : ℂ :=
  positivePrefix (fun n =>
    liouvilleUntwist F G n ((n : ℤ) + (h * q * d : ℕ)) *
      uncutNumericalEdge R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N /
        (N : ℂ)

def graphPhaseAtom (R : Finset ℕ) (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (i : GraphPairIndex) : ℂ :=
  v i.1 * graphPairAtom R (eligible i.1) h gate F G (N i.1) i.2.1 i.2.2

def graphSelectedEligible (eligible : ℤ → ℕ → ℕ → Prop)
    (t : Finset GraphPairIndex) (j : ℤ) (d q : ℕ) : Prop :=
  eligible j d q ∧ (j, (d, q)) ∈ t

theorem untwistedUncutPrefix_eq_graphPairAtom_sum {J : ℕ}
    (P : Fin J → Finset ℕ) (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N : ℕ) :
    untwistedUncutPrefix P R eligible h gate F G N =
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        graphPairAtom R eligible h gate F G N d q := by
  simp only [untwistedUncutPrefix, graphPairAtom, positivePrefix_sum_finite, sum_div]

lemma graphPairAtom_select (R : Finset ℕ) (eligible keep : ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N d q : ℕ) :
    graphPairAtom R (fun d q => eligible d q ∧ keep d q) h gate F G N d q =
      if keep d q then graphPairAtom R eligible h gate F G N d q else 0 := by
  by_cases hk : keep d q <;>
    simp [graphPairAtom, uncutNumericalEdge, hk, positivePrefix]

/-- The selected numerical subfamily is exactly an admissible
`eligible` test of the prefix form without a cutoff. -/
theorem graph_subfamily_sum {J : ℕ} (bins : Finset ℤ)
    (P : Fin J → Finset ℕ) (R : Finset ℕ) (eligible : ℤ → ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ)
    (N : ℤ → ℕ) (v : ℤ → ℂ) (t : Finset GraphPairIndex)
    (ht : t ⊆ graphPhaseIndices bins P R) :
    (∑ i ∈ t, graphPhaseAtom R eligible h gate F G N v i) =
      ∑ j ∈ bins, v j * untwistedUncutPrefix P R
        (graphSelectedEligible eligible t j) h gate F G (N j) := by
  have hfilter : (graphPhaseIndices bins P R).filter (fun i => i ∈ t) = t := by
    ext i
    simp only [mem_filter]
    exact ⟨fun hi => hi.2, fun hi => ⟨ht hi, hi⟩⟩
  calc
    _ = ∑ i ∈ graphPhaseIndices bins P R,
        if i ∈ t then graphPhaseAtom R eligible h gate F G N v i else 0 := by
      rw [← sum_filter, hfilter]
    _ = _ := by
      simp only [graphPhaseIndices, sum_product, graphPhaseAtom,
        untwistedUncutPrefix_eq_graphPairAtom_sum, mul_sum]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro q hq
      change _ = v j * graphPairAtom R
        (fun d q => eligible j d q ∧ (j, (d, q)) ∈ t) h gate F G (N j) d q
      rw [graphPairAtom_select]
      split_ifs <;> simp

/-- The finite phase comparison remains valid at S₀=0 because normalization
uses complex division and no division is canceled. -/
theorem graph_phases_of_subfamily_bounds {J : ℕ} (bins : Finset ℤ)
    (P : Fin J → Finset ℕ) (R : Finset ℕ) (eligible : ℤ → ℕ → ℕ → Prop)
    (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ)
    (N : ℤ → ℕ) (v : ℤ → ℂ) (ξ : ℤ → ℕ → ℕ → ℂ) (S₀ C : ℝ)
    (hS₀ : 0 ≤ S₀)
    (hξ : ∀ i ∈ graphPhaseIndices bins P R, ‖ξ i.1 i.2.1 i.2.2‖ ≤ 1)
    (hsub : ∀ t ⊆ graphPhaseIndices bins P R,
      ‖∑ j ∈ bins, v j * untwistedUncutPrefix P R
          (graphSelectedEligible eligible t j) h gate F G (N j)‖ / S₀ ≤ C) :
    ‖∑ i ∈ graphPhaseIndices bins P R,
      ξ i.1 i.2.1 i.2.2 * graphPhaseAtom R eligible h gate F G N v i‖ / S₀ ≤
        4 * C := by
  have hbound := completion_weighted_sum_from_subfamilies (graphPhaseIndices bins P R)
    (fun i => graphPhaseAtom R eligible h gate F G N v i / (S₀ : ℂ))
    (fun i => ξ i.1 i.2.1 i.2.2) C hξ (by
      intro t ht
      rw [← sum_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS₀]
      rw [graph_subfamily_sum bins P R eligible h gate F G N v t ht]
      exact hsub t ht)
  have he : (∑ i ∈ graphPhaseIndices bins P R,
      ξ i.1 i.2.1 i.2.2 * (graphPhaseAtom R eligible h gate F G N v i / (S₀ : ℂ))) =
        (∑ i ∈ graphPhaseIndices bins P R,
          ξ i.1 i.2.1 i.2.2 * graphPhaseAtom R eligible h gate F G N v i) / (S₀ : ℂ) := by
    simp only [sum_div, mul_div_assoc]
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS₀] at hbound
  exact hbound

lemma graph_totalPaddingBinMass_nonneg (D Q : Finset ℕ) (L η : ℝ) :
    0 ≤ totalPaddingBinMass D Q L η := by
  unfold totalPaddingBinMass
  apply sum_nonneg
  intro j hj
  apply sum_nonneg
  intro d hd
  apply sum_nonneg
  intro q hq
  split_ifs <;> positivity

/-- The full graph theorem with additional numerical phases.
The absolute choice of A,W is preserved; C and the threshold for L
still depend on the fixed h,E as in the original statement. -/
theorem complex_graph_fixed_scale_with_phases
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧
      ∀ (h : ℕ), 0 < h → ∀ (E : Finset ℕ)
        (_hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ _hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let R := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ (N : ℤ → ℕ) (v : ℤ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
      ∀ ξ : ℤ → ℕ → ℕ → ℂ,
        (∀ i ∈ graphPhaseIndices bins P R, ‖ξ i.1 i.2.1 i.2.2‖ ≤ 1) →
      ‖∑ i ∈ graphPhaseIndices bins P R,
          ξ i.1 i.2.1 i.2.2 *
            graphPhaseAtom R eligible h (fun _ _ _ => True) F G N v i‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
          C * η := by
  obtain ⟨A, W, hA, hW, hgraph⟩ := complex_graph_fixed_scale hP hBr
  refine ⟨A, W, hA, hW, ?_⟩
  intro h hh E hE
  obtain ⟨C, hC, hgraph⟩ := hgraph h hh E hE
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [hgraph] with L hgraph
  intro hL
  dsimp only
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let bins := paddingBinIndices L η
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let R := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
  intro eligible he hpos hbin F G hF hG N v hN hv ξ hξ
  have hsub (t : Finset GraphPairIndex) (ht : t ⊆ graphPhaseIndices bins P R) :
      ‖∑ j ∈ bins, v j * untwistedUncutPrefix P R
          (graphSelectedEligible eligible t j) h (fun _ _ _ => True) F G (N j)‖ /
        totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤ C * η := by
    have hg := hgraph hL (graphSelectedEligible eligible t)
      (by intro j hj d q hdq; exact he j hj d q hdq.1)
      (by intro j hj d q hdq; exact hpos j hj d q hdq.1)
      (by intro j hj d q hdq; exact hbin j hj d q hdq.1)
      F G hF hG N v hN hv
    simpa only [canonicalComplexUncutPrefix, J, η, bins, P, R] using hg
  have hb := graph_phases_of_subfamily_bounds bins P R eligible h
    (fun _ _ _ => True) F G N v ξ
    (totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η) (C * η)
    (graph_totalPaddingBinMass_nonneg _ _ _ _) hξ hsub
  simpa only [mul_assoc] using hb

end

end LambertDigits.Correlation.Construction
