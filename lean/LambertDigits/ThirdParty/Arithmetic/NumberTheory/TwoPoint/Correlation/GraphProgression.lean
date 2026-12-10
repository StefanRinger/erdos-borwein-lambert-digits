/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.GraphPhases
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.ProgressionPhases
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.UniformGraphPhases

/-! # Numerical progression masks in the graph without a cutoff

No additional factor of four or modulus factor is introduced.
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical
noncomputable section

lemma positivePrefix_progression_fourier (ℓ : ℕ) [NeZero ℓ]
    (r : ZMod ℓ) (K : ℤ → ℂ) (N : ℕ) :
    positivePrefix (fun n => if (n : ZMod ℓ) = r then K n else 0) N =
      (ℓ : ℂ)⁻¹ * ∑ a : ZMod ℓ, ZMod.stdAddChar (-(a * r)) *
        positivePrefix (fun n => ZMod.stdAddChar (a * (n : ZMod ℓ)) * K n) N := by
  have he (n : ℕ) := progression_phase_atom ℓ (fun _ : Unit => r)
    (fun _ : Unit => K) () (n : ℤ)
  simp only [Int.cast_natCast] at he
  unfold positivePrefix
  simp_rw [he]
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [mul_sum]

noncomputable def graphMaskedPairAtom (R : Finset ℕ)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (F G : ℤ → ℂ) (N ℓ : ℕ) [NeZero ℓ] (r : ℕ → ℕ → ZMod ℓ)
    (d q : ℕ) : ℂ :=
  positivePrefix (fun n => if (n : ZMod ℓ) = r d q then
    liouvilleUntwist F G n ((n : ℤ) + (h * q * d : ℕ)) *
      uncutNumericalEdge R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))
    else 0) N / (N : ℂ)

noncomputable def graphMaskedPhaseAtom (R : Finset ℕ)
    (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (F G : ℤ → ℂ) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (r : ℤ → ℕ → ℕ → ZMod ℓ) (i : GraphPairIndex) : ℂ :=
  v i.1 * graphMaskedPairAtom R (eligible i.1) h gate F G (N i.1) ℓ (r i.1)
    i.2.1 i.2.2

lemma graphMaskedPairAtom_fourier (R : Finset ℕ)
    (eligible : ℕ → ℕ → Prop) (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop)
    (F G : ℤ → ℂ) (N ℓ : ℕ) [NeZero ℓ] (r : ℕ → ℕ → ZMod ℓ)
    (d q : ℕ) :
    graphMaskedPairAtom R eligible h gate F G N ℓ r d q =
      (ℓ : ℂ)⁻¹ * ∑ a : ZMod ℓ, ZMod.stdAddChar (-(a * r d q)) *
        graphPairAtom R eligible h gate
          (fun n => ZMod.stdAddChar (a * (n : ZMod ℓ)) * F n) G N d q := by
  unfold graphMaskedPairAtom
  rw [positivePrefix_progression_fourier ℓ (r d q)
    (fun n : ℤ => liouvilleUntwist F G n (n + (h * q * d : ℕ)) *
      uncutNumericalEdge R eligible h gate d q n (n + (h * q * d : ℕ))) N,
    mul_div_assoc, sum_div]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [mul_div_assoc]
  congr 1
  unfold graphPairAtom
  congr 1
  unfold positivePrefix
  apply sum_congr rfl
  intro n _
  simp only [liouvilleUntwist, Int.cast_natCast]
  ring

lemma graphMaskedPhaseAtom_sum_fourier (s : Finset GraphPairIndex)
    (R : Finset ℕ) (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (r : ℤ → ℕ → ℕ → ZMod ℓ)
    (ξ : ℤ → ℕ → ℕ → ℂ) :
    (∑ i ∈ s, ξ i.1 i.2.1 i.2.2 *
      graphMaskedPhaseAtom R eligible h gate F G N v ℓ r i) =
      (ℓ : ℂ)⁻¹ * ∑ a : ZMod ℓ, ∑ i ∈ s,
        (ξ i.1 i.2.1 i.2.2 * ZMod.stdAddChar (-(a * r i.1 i.2.1 i.2.2))) *
          graphPhaseAtom R eligible h gate
            (fun n => ZMod.stdAddChar (a * (n : ZMod ℓ)) * F n) G N v i := by
  simp only [graphMaskedPhaseAtom, graphMaskedPairAtom_fourier]
  calc
    _ = ∑ i ∈ s, (ℓ : ℂ)⁻¹ * ∑ a : ZMod ℓ,
        (ξ i.1 i.2.1 i.2.2 * ZMod.stdAddChar (-(a * r i.1 i.2.1 i.2.2))) *
          graphPhaseAtom R eligible h gate
            (fun n => ZMod.stdAddChar (a * (n : ZMod ℓ)) * F n) G N v i := by
      apply sum_congr rfl
      intro i _
      simp only [mul_sum, graphPhaseAtom]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [← mul_sum, sum_comm]

/-- The extra phase and the progression phase are combined before applying
one numerical-phase test. There is no second four-subfamily loss. -/
theorem graph_mask_from_phased_tests (s : Finset GraphPairIndex)
    (R : Finset ℕ) (eligible : ℤ → ℕ → ℕ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (F G : ℤ → ℂ) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (r : ℤ → ℕ → ℕ → ZMod ℓ)
    (ξ : ℤ → ℕ → ℕ → ℂ) (B : ℝ)
    (hξ : ∀ i ∈ s, ‖ξ i.1 i.2.1 i.2.2‖ ≤ 1)
    (htest : ∀ (u : ℤ → ℂ) (ζ : ℤ → ℕ → ℕ → ℂ),
      (∀ n, ‖u n‖ ≤ 1) → (∀ i ∈ s, ‖ζ i.1 i.2.1 i.2.2‖ ≤ 1) →
      ‖∑ i ∈ s, ζ i.1 i.2.1 i.2.2 *
        graphPhaseAtom R eligible h gate (fun n => u n * F n) G N v i‖ ≤ B) :
    ‖∑ i ∈ s, ξ i.1 i.2.1 i.2.2 *
      graphMaskedPhaseAtom R eligible h gate F G N v ℓ r i‖ ≤ B := by
  rw [graphMaskedPhaseAtom_sum_fourier, norm_mul, norm_inv, Complex.norm_natCast]
  have hℓ : (ℓ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have ha (a : ZMod ℓ) :
      ‖∑ i ∈ s,
        (ξ i.1 i.2.1 i.2.2 * ZMod.stdAddChar (-(a * r i.1 i.2.1 i.2.2))) *
          graphPhaseAtom R eligible h gate
            (fun n => ZMod.stdAddChar (a * (n : ZMod ℓ)) * F n) G N v i‖ ≤ B := by
    apply htest (fun n : ℤ => ZMod.stdAddChar (a * (n : ZMod ℓ)))
      (fun j d q => ξ j d q * ZMod.stdAddChar (-(a * r j d q)))
    · intro n
      simp only [ZMod.stdAddChar_apply, Circle.norm_coe, le_refl]
    · intro i hi
      simpa only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one] using hξ i hi
  calc
    _ ≤ (ℓ : ℝ)⁻¹ * ∑ a : ZMod ℓ,
        ‖∑ i ∈ s,
          (ξ i.1 i.2.1 i.2.2 * ZMod.stdAddChar (-(a * r i.1 i.2.1 i.2.2))) *
            graphPhaseAtom R eligible h gate
              (fun n => ZMod.stdAddChar (a * (n : ZMod ℓ)) * F n) G N v i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (ℓ : ℝ)⁻¹ * ∑ _a : ZMod ℓ, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => ha a)) (by positivity)
    _ = B := by simp [ZMod.card, hℓ]

/-- The arithmetic modulus is arbitrary at this graph stage; its size
will only be used by the centering and final normalization. -/
theorem uniform_truncated_masked_graph :
    ∃ (A : ℕ) (W τ C : ℝ),
      1000 ≤ A ∧ 10 ≤ W ∧ 0 < τ ∧ τ ≤ 1 / 100 ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop,
      ∀ (h : ℕ), 0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      ∀ _hL : 1 ≤ L,
      let J := primeSupplyCount W L
      let η := Real.exp (-(J : ℝ))
      let bins := paddingBinIndices L η
      let P := centeredPrimeBands (sievePrimesUpTo L)
        (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply (sievePrimesUpTo L) L
      let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
      ∀ eligible : ℤ → ℕ → ℕ → Prop,
        (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → 0 < d ∧ 0 < q) →
        (∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (F G : ℤ → ℂ), (∀ n, ‖F n‖ ≤ 1) → (∀ n, ‖G n‖ ≤ 1) →
      ∀ (N : ℤ → ℕ) (v : ℤ → ℂ) (ξ : ℤ → ℕ → ℕ → ℂ),
        (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
        (∀ j ∈ bins, ‖v j‖ ≤ 1) →
        (∀ i ∈ graphPhaseIndices bins P R, ‖ξ i.1 i.2.1 i.2.2‖ ≤ 1) →
      ∀ (ℓ : ℕ) [NeZero ℓ] (r : ℤ → ℕ → ℕ → ZMod ℓ),
      ‖∑ i ∈ graphPhaseIndices bins P R,
          ξ i.1 i.2.1 i.2.2 *
            graphMaskedPhaseAtom R eligible h (fun _ _ _ => True) F G N v ℓ r i‖ /
        totalPaddingBinMass (primeTupleDivisors P) Q L η ≤ C * L ^ (-τ) := by
  obtain ⟨A, W, τ, C, hA, hW, hτ, hτsmall, hC, hg⟩ :=
    uniform_truncated_phased_graph
  refine ⟨A, W, τ, C, hA, hW, hτ, hτsmall, hC, ?_⟩
  filter_upwards [hg] with L hg
  intro h hh hsmall hL
  dsimp only
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let bins := paddingBinIndices L η
  let P := centeredPrimeBands (sievePrimesUpTo L)
    (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply (sievePrimesUpTo L) L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let S := totalPaddingBinMass (primeTupleDivisors P) Q L η
  intro eligible he hpos hbin F G hF hG N v ξ hN hv hξ ℓ _ r
  have hS0 : 0 ≤ S := graph_totalPaddingBinMass_nonneg _ _ _ _
  by_cases hS : S = 0
  · change ‖_‖ / S ≤ _
    rw [hS, div_zero]
    positivity
  · have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    have ht (u : ℤ → ℂ) (ζ : ℤ → ℕ → ℕ → ℂ)
        (hu : ∀ n, ‖u n‖ ≤ 1)
        (hζ : ∀ i ∈ graphPhaseIndices bins P R, ‖ζ i.1 i.2.1 i.2.2‖ ≤ 1) :
        ‖∑ i ∈ graphPhaseIndices bins P R, ζ i.1 i.2.1 i.2.2 *
          graphPhaseAtom R eligible h (fun _ _ _ => True)
            (fun n => u n * F n) G N v i‖ ≤ (C * L ^ (-τ)) * S := by
      have huf (n : ℤ) : ‖u n * F n‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_mul (hu n) (hF n) (norm_nonneg _) zero_le_one).trans
          (by norm_num)
      exact (div_le_iff₀ hSp).mp
        (hg h hh hsmall hL eligible he hpos hbin (fun n => u n * F n) G huf hG
          N v ζ hN hv hζ)
    apply (div_le_iff₀ hSp).mpr
    exact graph_mask_from_phased_tests (graphPhaseIndices bins P R) R eligible h
      (fun _ _ _ => True) F G N v ℓ r ξ ((C * L ^ (-τ)) * S) hξ ht

end
end LambertDigits.Correlation.Construction
