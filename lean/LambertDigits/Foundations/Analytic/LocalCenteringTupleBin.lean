import LambertDigits.Foundations.Analytic.LocalCenteringRoughBin
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedTupleProfiles
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.QuantitativeTupleBins
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.CanonicalPartialWindows

/-! Adapted from `LambertDigits.ThirdParty.Arithmetic/NumberTheory/TwoPoint/Bounds/QuantitativeTupleBins.lean` in the imported arithmetic library (Apache-2.0)

# A phased partial tuple bin with its exact remaining mass

 localized SI version. The actual bin condition produces the real
rough window after dilation. The real denominator T is rewritten exactly
as T/u. The positive weights 1/u sum to the harmonic mass of the retained
columns.
-/

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

/-- Paper: as:parametric, only nonempty actually consumed partial-tuple pieces require SI.
-/
theorem localPhasedPartialTupleBin :
    ∃ C_R : ℝ, 0 < C_R ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : ℕ) (P : Fin J → Finset ℕ),
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j k, k ≠ j → Disjoint (P j) (P k)) →
      ∀ (I : Finset (Fin J)) (q : ℕ), 0 < q →
      ∀ (eligible : ℕ → ℕ → Prop) (j : ℤ) (x B₀ η : ℝ),
      Real.exp (L ^ (1000 : ℝ)) ≤ x → 0 ≤ B₀ → 0 < η → η < Real.log 2 →
      (∀ d, eligible d q → actualPaddingBin η (Real.log d) j q) →
      ∀ (f g : ℕ → ℂ), UnitBoundedMultiplicative f → UnitBoundedMultiplicative g →
      ∀ (h ℓ : ℕ), ∀ [NeZero ℓ], ∀ b : ZMod ℓ,
      0 < h → (h : ℝ) ≤ L ^ (1 / 100 : ℝ) →
      (∀ y : (i : {i // i ∉ I}) → P i,
        IsUnit ((q * ∏ i, (y i).val : ℕ) : ZMod ℓ)) →
      (∀ y : (i : {i // i ∉ I}) → P i,
        LocalUnitPowers f (q * ∏ i, (y i).val)) →
      (∀ y : (i : {i // i ∉ I}) → P i,
        LocalUnitPowers g (q * ∏ i, (y i).val)) →
      (∀ z ∈ primeTupleSlice P I,
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ Real.exp (2 * L) ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z) →
      (∀ y : (i : {i // i ∉ I}) → P i,
        ((primeTupleSlice P I).filter
          (fun z => eligible ((∏ i, (y i).val) * z) q)).Nonempty →
        let M := Real.exp ((j : ℝ) * η) / (q * ∏ i, (y i).val : ℕ)
        (∀ α : ℝ, originalShortIntervalSum f (Nat.ceil M) (x * M) α ≤
          B₀ * (x * M) * (Nat.ceil M : ℝ) * L ^ (-4 / 5 : ℝ)) ∨
        (∀ α : ℝ, originalShortIntervalSum g (Nat.ceil M) (x * M) α ≤
          B₀ * (x * M) * (Nat.ceil M : ℝ) * L ^ (-4 / 5 : ℝ))) →
      ‖positivePrefix (tuplePhasedPartialProfile P I q eligible f g ℓ b h)
          ⌊x * Real.exp ((j : ℝ) * η)⌋₊ /
          ((x * Real.exp ((j : ℝ) * η) : ℝ) : ℂ)‖ ≤
        ((ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ)) *
          ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i)) := by
  obtain ⟨C_R, hC_R, hrough⟩ := localPhasedRoughRealBin
  refine ⟨C_R, hC_R, ?_⟩
  filter_upwards [hrough] with L hrough
  intro J P hp hd I q hq eligible j x B₀ η hx hB₀ hη hηlog hbin
    f g hf hg h ℓ _ b hhpos hh hunit hflocal hglocal hZ hsi
  let T : ℝ := x * Real.exp ((j : ℝ) * η)
  let E : ℝ := (ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1) * L ^ (-21 / 20 : ℝ)
  have hxp : 0 < x := (Real.exp_pos _).trans_le hx
  have hT : 0 < T := mul_pos hxp (Real.exp_pos _)
  have hu (y : (i : {i // i ∉ I}) → P i) : 0 < q * ∏ i, (y i).val :=
    Nat.mul_pos hq (prod_pos fun i _ => (hp i _ (y i).property).pos)
  have hmean (y : (i : {i // i ∉ I}) → P i) :
      ‖positivePrefix (phasedRoughProfile f g ℓ b
        ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) h)
        ⌊T / (q * ∏ i, (y i).val : ℕ)⌋₊ /
        ((T / (q * ∏ i, (y i).val : ℕ) : ℝ) : ℂ)‖ ≤ E := by
    have htp : 0 < ∏ i, (y i).val := prod_pos fun i _ => (hp i _ (y i).property).pos
    have hZb : ∀ z ∈ (primeTupleSlice P I).filter
        (fun z => eligible ((∏ i, (y i).val) * z) q),
        Real.exp ((j : ℝ) * η) / (q * ∏ i, (y i).val : ℕ) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ Real.exp η *
          (Real.exp ((j : ℝ) * η) / (q * ∏ i, (y i).val : ℕ)) ∧
        Real.exp (L ^ (199 / 200 : ℝ)) ≤ (z : ℝ) ∧
        (z : ℝ) ≤ Real.exp (2 * L) ∧
        HasNoPrimeFactorBelow (Real.exp (L ^ (99 / 100 : ℝ))) z := by
      intro z hz
      have hzs := (mem_filter.mp hz).1
      have hze := (mem_filter.mp hz).2
      have hzpos := primeTupleSlice_pos P I hp hzs
      have hwindow := partial_bin_window q (∏ i, (y i).val) z hq htp hzpos η j
        (hbin _ hze)
      exact ⟨hwindow.1, hwindow.2, (hZ z hzs).1, (hZ z hzs).2.1, (hZ z hzs).2.2⟩
    have hb := hrough f g (unitBoundedMultiplicative_oneBounded hf)
      (unitBoundedMultiplicative_oneBounded hg) h ℓ b x B₀ η
      (Real.exp ((j : ℝ) * η) / (q * ∏ i, (y i).val : ℕ))
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q))
      hx hB₀ hη hηlog hhpos hh hZb (hsi y)
    simpa only [T, E, mul_div_assoc] using hb
  change ‖positivePrefix (tuplePhasedPartialProfile P I q eligible f g ℓ b h) ⌊T⌋₊ /
      (T : ℂ)‖ ≤ E * ((1 / (q : ℝ)) * ∏ i : {i // i ∉ I}, primeHarmonicMass (P i))
  rw [tuplePhasedPartialProfile_real_prefix P hp hd I q hq eligible f g hf hg
    ℓ b h hunit hflocal hglocal T hT]
  calc
    _ ≤ ∑ y : (i : {i // i ∉ I}) → P i,
        ‖(1 / ((q * ∏ i, (y i).val : ℕ) : ℂ)) *
          (positivePrefix (phasedRoughProfile f g ℓ b
            ((primeTupleSlice P I).filter (fun z => eligible ((∏ i, (y i).val) * z) q)) h)
            ⌊T / (q * ∏ i, (y i).val : ℕ)⌋₊ /
            ((T / (q * ∏ i, (y i).val : ℕ) : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ y : (i : {i // i ∉ I}) → P i,
        E * (1 / ((q * ∏ i, (y i).val : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro y _
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hmean y)
        (show 0 ≤ 1 / ((q * ∏ i, (y i).val : ℕ) : ℝ) by positivity)
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simpa only [Nat.cast_mul, Nat.cast_prod] using retained_tuple_reciprocal_sum P I q

#print axioms localPhasedPartialTupleBin
end LambertDigits.Foundations.Analytic
