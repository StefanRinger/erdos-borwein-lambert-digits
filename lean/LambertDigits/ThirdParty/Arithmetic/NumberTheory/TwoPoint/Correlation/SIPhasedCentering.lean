/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIPartialTupleBin
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Walks.CanonicalCenteringBins

/-! # Finite centering with phases and positive padding masses
-/

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset Filter
open scoped Classical

noncomputable def phasedNonrawBin {J : ℕ} (P : Fin J → Finset ℕ)
    (Q : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (f g : ℕ → ℂ) (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ q ∈ Q, (weight q : ℂ) *
    ((positivePrefix (tuplePhasedCenteredProfile P q eligible f g ℓ b h) ⌊T⌋₊ -
      positivePrefix (tuplePhasedPartialProfile P ∅ q eligible f g ℓ b h) ⌊T⌋₊) /
        (T : ℂ))

lemma tuplePhasedCenteredProfile_nonraw_real_prefix {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) (T : ℝ) :
    (positivePrefix (tuplePhasedCenteredProfile P q eligible f g ℓ b h) ⌊T⌋₊ -
      positivePrefix (tuplePhasedPartialProfile P ∅ q eligible f g ℓ b h) ⌊T⌋₊) /
        (T : ℂ) =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card *
          (positivePrefix (tuplePhasedPartialProfile P I q eligible f g ℓ b h) ⌊T⌋₊ /
            (T : ℂ)) := by
  have hp : positivePrefix (fun n => tuplePhasedCenteredProfile P q eligible f g ℓ b h n -
      tuplePhasedPartialProfile P ∅ q eligible f g ℓ b h n) ⌊T⌋₊ =
      positivePrefix (tuplePhasedCenteredProfile P q eligible f g ℓ b h) ⌊T⌋₊ -
        positivePrefix (tuplePhasedPartialProfile P ∅ q eligible f g ℓ b h) ⌊T⌋₊ := by
    simp only [positivePrefix, sum_sub_distrib]
  rw [← hp]
  simp_rw [tuplePhasedCenteredProfile_nonraw P hprime hdisjoint q hcop eligible f g ℓ b h]
  rw [positivePrefix_sum_finite, sum_div]
  apply sum_congr rfl
  intro I _
  rw [positivePrefix_const_mul]
  ring

/-- Summation with positive weights and exactly the residual mass
from the dilation. -/
lemma si_phased_nonraw_bin_bound {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (hmass : ∀ j, 1 ≤ primeHarmonicMass (P j))
    (Q : Finset ℕ) (weight : ℕ → ℝ) (hweight : ∀ q ∈ Q, 0 ≤ weight q)
    (hcop : ∀ q ∈ Q, ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (f g : ℕ → ℂ)
    (ℓ : ℕ) [NeZero ℓ] (b : ZMod ℓ) (h : ℕ) (T E : ℝ) (hE : 0 ≤ E)
    (hbound : ∀ q ∈ Q, ∀ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
      ‖positivePrefix (tuplePhasedPartialProfile P I q eligible f g ℓ b h) ⌊T⌋₊ /
        (T : ℂ)‖ ≤ E * ((1 / (q : ℝ)) *
          ∏ i : {i // i ∉ I}, primeHarmonicMass (P i))) :
    ‖phasedNonrawBin P Q weight eligible f g ℓ b h T‖ ≤
      E * (2 : ℝ) ^ J * (∑ q ∈ Q, weight q / (q : ℝ)) *
        ∏ j, primeHarmonicMass (P j) := by
  let V := ∏ j, primeHarmonicMass (P j)
  have hV : 0 ≤ V := prod_nonneg fun j _ => zero_le_one.trans (hmass j)
  have hc : (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
      (2 : ℝ) ^ J := by
    have hn := card_le_card (filter_subset (s := (univ : Finset (Fin J)).powerset)
      (p := Finset.Nonempty))
    simpa only [card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      using (show (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
        ((univ : Finset (Fin J)).powerset.card : ℝ) by exact_mod_cast hn)
  unfold phasedNonrawBin
  calc
    _ ≤ ∑ q ∈ Q, ‖(weight q : ℂ) *
        ((positivePrefix (tuplePhasedCenteredProfile P q eligible f g ℓ b h) ⌊T⌋₊ -
          positivePrefix (tuplePhasedPartialProfile P ∅ q eligible f g ℓ b h) ⌊T⌋₊) /
            (T : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, weight q * ((2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V)) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight q hq),
        tuplePhasedCenteredProfile_nonraw_real_prefix P hprime hdisjoint q (hcop q hq)]
      apply mul_le_mul_of_nonneg_left _ (hweight q hq)
      calc
        _ ≤ ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            ‖(-1 : ℂ) ^ I.card *
              (positivePrefix (tuplePhasedPartialProfile P I q eligible f g ℓ b h) ⌊T⌋₊ /
                (T : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ _I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            E * (1 / (q : ℝ)) * V := by
          apply sum_le_sum
          intro I hI
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          apply (hbound q hq I hI).trans
          have hv := complement_product_le (fun j => primeHarmonicMass (P j)) hmass I
          dsimp only [V]
          calc
            _ = (E * (1 / (q : ℝ))) *
                ∏ j : {j // j ∉ I}, primeHarmonicMass (P j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
        _ ≤ (2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro q _
      dsimp only [V]
      ring

/-- Partial errors with phases over all actual bins. The arithmetic
hypotheses concern only finite prime columns and padding divisors;
all analytic constants are chosen before them. -/
theorem si_phased_centering_bins :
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
      (ShortIntervalCondition B₀ L x η f ∨ ShortIntervalCondition B₀ L x η g) →
      ‖∑ j ∈ paddingBinIndices L η,
        phasedNonrawBin P Q weight (eligible j) f g ℓ b h
          (x * Real.exp ((j : ℝ) * η))‖ ≤
        (101 * ((ℓ : ℝ) * C_R * (1 + B₀) * (2 * (h : ℝ) + 1))) *
          η⁻¹ * (2 : ℝ) ^ J * L ^ (-1 / 20 : ℝ) *
          (∑ q ∈ Q, weight q / (q : ℝ)) * ∏ j, primeHarmonicMass (P j) := by
  obtain ⟨C_R, hC_R, hpartial⟩ := si_phased_partial_tuple_bin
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
    (hZ I hIne) hsi

end LambertDigits.Correlation.Construction
