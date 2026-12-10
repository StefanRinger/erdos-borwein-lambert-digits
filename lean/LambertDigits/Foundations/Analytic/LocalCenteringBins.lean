import LambertDigits.Foundations.Analytic.LocalCenteringTupleBin
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIPhasedCentering

noncomputable section
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Interface LambertDigits.Correlation.Construction LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

/-- Paper: as:parametric. SI for one fixed function,
only at the actual nonempty partial-tuple pieces of the centering expansion.
The bin width eta is one fixed input, not universally assumed.
-/
def CenteringPieceSI {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
    (eligible : ℤ → ℕ → ℕ → Prop) (L x B₀ η : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ j ∈ paddingBinIndices L η, ∀ q ∈ Q, ∀ I : Finset (Fin J), I.Nonempty →
    ∀ y : (i : {i // i ∉ I}) → P i,
      ((primeTupleSlice P I).filter
        (fun z => eligible j ((∏ i, (y i).val) * z) q)).Nonempty →
      let M := Real.exp ((j : ℝ) * η) / (q * ∏ i, (y i).val : ℕ)
      ∀ α : ℝ, originalShortIntervalSum f (Nat.ceil M) (x * M) α ≤
        B₀ * (x * M) * (Nat.ceil M : ℝ) * L ^ (-4 / 5 : ℝ)

/-- Paper: as:centering, finite bin summation with SI only
on nonempty consumed pieces and one fixed choice of the good factor.
-/
theorem localCenteringBins :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      (∀ j, 1 ≤ primeHarmonicMass (P j)) →
      ∀ (Q : Finset ℕ) (weight : ℕ → ℝ),
      (∀ q ∈ Q, 0 < q) → (∀ q ∈ Q, 0 ≤ weight q) →
      (∀ q ∈ Q, ∀ j, ∀ p ∈ P j, q.Coprime p) →
      ∀ (eligible : ℤ → ℕ → ℕ → Prop) (x B₀ η : ℝ),
      Real.exp (L ^ (1000 : ℝ)) ≤ x → 0 ≤ B₀ → 0 < η → η < Real.log 2 →
      (∀ j d q, eligible j d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (h ℓ : ℕ), ∀ [NeZero ℓ], ∀ b : ZMod ℓ,
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (∀ q ∈ Q, ∀ I : Finset (Fin J), I.Nonempty →
        ∀ y : (i : {i // i ∉ I}) → P i,
          IsUnit ((q * ∏ i, (y i).val : ℕ) : ZMod ℓ)) →
      (∀ q ∈ Q, ∀ I : Finset (Fin J), I.Nonempty →
        ∀ y : (i : {i // i ∉ I}) → P i,
          LocalUnitPowers f (q * ∏ i, (y i).val)) →
      (∀ q ∈ Q, ∀ I : Finset (Fin J), I.Nonempty →
        ∀ y : (i : {i // i ∉ I}) → P i,
          LocalUnitPowers g (q * ∏ i, (y i).val)) →
      (∀ I : Finset (Fin J), I.Nonempty → ∀ z ∈ primeTupleSlice P I,
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ Real.exp (2 * L) ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      (CenteringPieceSI P Q eligible L x B₀ η f ∨ CenteringPieceSI P Q eligible L x B₀ η g) →
      ‖∑ j ∈ paddingBinIndices L η,
        phasedNonrawBin P Q weight (eligible j) f g ℓ b h
          (x * Real.exp ((j : ℝ) * η))‖ ≤
        (101 * ((ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1))) *
          η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) *
          (∑ q ∈ Q, weight q / (q : ℝ)) * ∏ j, primeHarmonicMass (P j) := by
  obtain ⟨C_R, hC_R, hpartial⟩ := localPhasedPartialTupleBin
  refine ⟨C_R, hC_R, ?_⟩
  filter_upwards [hpartial, eventually_ge_atTop (1 : ℝ)] with L hpartial hL
  intro J P hp hd hmass Q weight hQ hweight hcop eligible x B₀ η hx hB₀ hη hηlog
    hbin f g hf hg h ℓ _ b hhpos hh hunit hflocal hglocal hZ hsi
  have hηone : η ≤ 1 := by
    have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  apply (norm_sum_le _ _).trans
  apply bin_partial_error_sum_bound L η
    ((ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1))
    (∑ q ∈ Q, weight q / (q : ℝ)) (∏ j, primeHarmonicMass (P j)) J
    hL hη hηone (by positivity)
    (sum_nonneg fun q hq => div_nonneg (hweight q hq) (Nat.cast_nonneg q))
    (prod_nonneg fun j _ => zero_le_one.trans (hmass j))
  intro j hj
  apply si_phased_nonraw_bin_bound P hp hd hmass Q weight hweight hcop (eligible j)
    f g ℓ b h (x * Real.exp ((j : ℝ) * η))
    (((ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1)) * L ^ (-21 / 20 : ℝ))
    (by positivity)
  intro q hq I hI
  have hIne : I.Nonempty := (mem_filter.mp hI).2
  exact hpartial J P hp hd I q (hQ q hq) (eligible j) j x B₀ η hx hB₀ hη hηlog
    (fun d hdq => hbin j d q hdq) f g hf hg h ℓ b hhpos hh
    (hunit q hq I hIne) (hflocal q hq I hIne) (hglocal q hq I hIne)
    (hZ I hIne) (by
      intro y hne
      rcases hsi with hleft | hright
      · exact Or.inl (hleft j hj q hq I hIne y hne)
      · exact Or.inr (hright j hj q hq I hIne y hne))

#print axioms localCenteringBins
end LambertDigits.Foundations.Analytic
