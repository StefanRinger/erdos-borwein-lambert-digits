/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedTupleProfiles
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.FullNumericalBins
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.FullTupleBinIdentity

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

noncomputable def phasedBasePair (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (b : ZMod l) (h n : ℕ) : ℂ :=
  progressionSequence f l b n * g (n + h)

noncomputable def phasedFullProfile (f g : ℕ → ℂ) (l : ℕ) [NeZero l]
    (b : ZMod l) (u h n : ℕ) : ℂ :=
  natDivisibilityIndicator u n * phasedProgressionPair f g l b u h n

lemma phasedBasePair_oneBounded (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) :
    OneBounded (phasedBasePair f g l b h) := by
  intro n hn
  unfold phasedBasePair progressionSequence
  split_ifs
  · rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hf.1 n) (hg.1 (n + h))
      (norm_nonneg _) zero_le_one
  · simp only [zero_mul, norm_zero, zero_le_one]

lemma phasedFullProfile_prefix (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (u h N : ℕ)
    (hu : 0 < u) (hunit : IsUnit (u : ZMod l))
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u) :
    positivePrefix (phasedFullProfile f g l b u h) N =
      positivePrefix (phasedBasePair f g l b h) (N / u) := by
  unfold phasedFullProfile
  rw [divisibility_positivePrefix _ u N hu]
  unfold positivePrefix
  apply sum_congr rfl
  intro n hn
  have hd := phasedProgressionPair_dilate f g hf hg l b u (n + 1) 1 h
    hu (by omega) (by norm_num) hunit hfu hgu
  simpa [phasedBasePair, phasedProgressionPair, dilationPhase, hf.2.1, hg.2.1] using hd

lemma phasedFullProfile_real_prefix (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (u h : ℕ)
    (hu : 0 < u) (hunit : IsUnit (u : ZMod l))
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u)
    (T : ℝ) (hT : 0 < T) :
    positivePrefix (phasedFullProfile f g l b u h) ⌊T⌋₊ / (T : ℂ) =
      (1 / (u : ℂ)) *
        (positivePrefix (phasedBasePair f g l b h) ⌊T / u⌋₊ / ((T / u : ℝ) : ℂ)) := by
  rw [phasedFullProfile_prefix f g hf hg l b u h _ hu hunit hfu hgu]
  exact phased_real_divisor_denominator _ u hu T hT

lemma phasedFullProfile_bin_error (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (u h : ℕ)
    (hu : 0 < u) (hunit : IsUnit (u : ZMod l))
    (hfu : LocalUnitPowers f u) (hgu : LocalUnitPowers g u)
    (X T η : ℝ) (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : X * Real.exp (-η) ≤ T / u) (hhi : T / u ≤ X) :
    ‖positivePrefix (phasedFullProfile f g l b u h) ⌊T⌋₊ / (T : ℂ) -
      (1 / (u : ℂ)) *
        (positivePrefix (phasedBasePair f g l b h) ⌊X⌋₊ / (X : ℂ))‖ ≤
      (1 / (u : ℝ)) * (2 * η + 1 / X) := by
  have hY : 0 < T / u := (mul_pos hX (Real.exp_pos _)).trans_le hlo
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hT : 0 < T := by
    rcases div_pos_iff.mp hY with hp | hn
    · exact hp.1
    · linarith [hn.2]
  rw [phasedFullProfile_real_prefix f g hf hg l b u h hu hunit hfu hgu T hT,
    ← mul_sub, norm_mul]
  have hc := real_prefix_log_bin _ (phasedBasePair_oneBounded f g hf hg l b h)
    X (T / u) η hX hη hlo hhi
  simpa only [norm_div, norm_one, Complex.norm_natCast] using
    mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1 / (u : ℝ))

lemma phased_full_family_error {ι : Type*} (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (U : Finset ι) (u : ι → ℕ) (weight : ι → ℝ)
    (hweight : ∀ i ∈ U, 0 ≤ weight i) (hu : ∀ i ∈ U, 0 < u i)
    (hunit : ∀ i ∈ U, IsUnit (u i : ZMod l))
    (hflocal : ∀ i ∈ U, LocalUnitPowers f (u i))
    (hglocal : ∀ i ∈ U, LocalUnitPowers g (u i))
    (X T η : ℝ) (hX : 0 < X) (hη : 0 ≤ η)
    (hlo : ∀ i ∈ U, X * Real.exp (-η) ≤ T / u i)
    (hhi : ∀ i ∈ U, T / u i ≤ X) :
    ‖(∑ i ∈ U, (weight i : ℂ) *
        (positivePrefix (phasedFullProfile f g l b (u i) h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ i ∈ U, weight i / (u i : ℝ) : ℝ) : ℂ) *
        (positivePrefix (phasedBasePair f g l b h) ⌊X⌋₊ / (X : ℂ))‖ ≤
      (∑ i ∈ U, weight i / (u i : ℝ)) * (2 * η + 1 / X) := by
  let F := positivePrefix (phasedBasePair f g l b h) ⌊X⌋₊ / (X : ℂ)
  have he : (∑ i ∈ U, (weight i : ℂ) *
      (positivePrefix (phasedFullProfile f g l b (u i) h) ⌊T⌋₊ / (T : ℂ))) -
      ((∑ i ∈ U, weight i / (u i : ℝ) : ℝ) : ℂ) * F =
      ∑ i ∈ U, (weight i : ℂ) *
        ((positivePrefix (phasedFullProfile f g l b (u i) h) ⌊T⌋₊ / (T : ℂ)) -
          (1 / (u i : ℂ)) * F) := by
    push_cast
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ U, weight i * ((1 / (u i : ℝ)) * (2 * η + 1 / X)) := by
      apply sum_le_sum
      intro i hiU
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight i hiU)]
      exact mul_le_mul_of_nonneg_left
        (phasedFullProfile_bin_error f g hf hg l b (u i) h (hu i hiU) (hunit i hiU)
          (hflocal i hiU) (hglocal i hiU) X T η hX hη (hlo i hiU) (hhi i hiU))
        (hweight i hiU)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring

noncomputable def phasedNumericalBin (D R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (f g : ℕ → ℂ) (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) : ℂ :=
  ∑ e ∈ numericalBinPairs D R L η j, (actualPaddingCoefficient e.2 : ℂ) *
    (positivePrefix (phasedFullProfile f g l b (e.2 * e.1) h) ⌊T⌋₊ / (T : ℂ))

lemma phasedNumericalBin_error (D R : Finset ℕ) (L η X : ℝ)
    (hX : 0 < X) (hη : 0 ≤ η) (j : ℤ) (f g : ℕ → ℂ)
    (hf : UnitBoundedMultiplicative f) (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ d ∈ D, ∀ q ∈ R, IsUnit ((q * d : ℕ) : ZMod l))
    (hflocal : ∀ d ∈ D, ∀ q ∈ R, LocalUnitPowers f (q * d))
    (hglocal : ∀ d ∈ D, ∀ q ∈ R, LocalUnitPowers g (q * d)) :
    ‖phasedNumericalBin D R L η j f g l b h (X * Real.exp ((j : ℝ) * η)) -
      (numericalBinHarmonicMass D R L η j : ℂ) *
        (positivePrefix (phasedBasePair f g l b h) ⌊X⌋₊ / (X : ℂ))‖ ≤
      numericalBinHarmonicMass D R L η j * (2 * η + 1 / X) := by
  have he (e : ℕ × ℕ) (he : e ∈ numericalBinPairs D R L η j) :
      e.1 ∈ D ∧ e.2 ∈ R ∧ numericalBinEligible L η j e.1 e.2 := by
    simpa only [numericalBinPairs, mem_filter, mem_product, and_assoc] using he
  have hb := phased_full_family_error f g hf hg l b h (numericalBinPairs D R L η j)
    (fun e => e.2 * e.1) (fun e => actualPaddingCoefficient e.2)
    (fun e _ => actualPaddingCoefficient_nonneg e.2)
    (fun e he' => Nat.mul_pos (he e he').2.2.2.1 (he e he').2.2.1)
    (fun e he' => hunit e.1 (he e he').1 e.2 (he e he').2.1)
    (fun e he' => hflocal e.1 (he e he').1 e.2 (he e he').2.1)
    (fun e he' => hglocal e.1 (he e he').1 e.2 (he e he').2.1)
    X (X * Real.exp ((j : ℝ) * η)) η hX hη
    (fun e he' => by
      simpa only [Nat.mul_comm] using (actualPaddingBin_cutoff e.1 e.2
        (he e he').2.2.1 (he e he').2.2.2.1 η X hX j (he e he').2.2.2.2.2).1)
    (fun e he' => by
      simpa only [Nat.mul_comm] using (actualPaddingBin_cutoff e.1 e.2
        (he e he').2.2.1 (he e he').2.2.2.1 η X hX j (he e he').2.2.2.2.2).2)
  simpa only [phasedNumericalBin, numericalBinHarmonicMass, Nat.mul_comm] using hb

lemma phasedNumericalBin_tuple {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (L η : ℝ) (j : ℤ) (f g : ℕ → ℂ)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ) (T : ℝ) :
    phasedNumericalBin (primeTupleDivisors P) R L η j f g l b h T =
      ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        (positivePrefix
          (tuplePhasedPartialProfile P ∅ q (numericalBinEligible L η j) f g l b h)
          ⌊T⌋₊ / (T : ℂ)) := by
  simp only [phasedNumericalBin, numericalBinPairs, sum_filter, sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [primeTupleDivisors, sum_image]
  · have hprofile : tuplePhasedPartialProfile P ∅ q (numericalBinEligible L η j)
        f g l b h = fun n => ∑ x : (i : Fin J) → P i,
          if numericalBinEligible L η j (∏ i, (x i).val) q then
            phasedFullProfile f g l b (q * ∏ i, (x i).val) h n else 0 := by
      funext n
      exact tuplePhasedPartialProfile_empty P q (numericalBinEligible L η j) f g l b h n
    rw [hprofile, positivePrefix_sum_finite, sum_div, mul_sum]
    simp_rw [positivePrefix_ite_const]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all only [zero_div, mul_zero]
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

/-- Full terms across every numerical bin approximate the original
progression correlation with its actual total harmonic mass. -/
theorem phasedNumericalBins_error (D Q : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (hQ : ∀ p ∈ Q, p.Prime)
    (L η X : ℝ) (hL : 1 ≤ L) (hX : 0 < X) (hη : 0 ≤ η)
    (f g : ℕ → ℂ) (hf : UnitBoundedMultiplicative f)
    (hg : UnitBoundedMultiplicative g)
    (l : ℕ) [NeZero l] (b : ZMod l) (h : ℕ)
    (hunit : ∀ d ∈ D,
      ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        IsUnit ((q * d : ℕ) : ZMod l))
    (hflocal : ∀ d ∈ D,
      ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        LocalUnitPowers f (q * d))
    (hglocal : ∀ d ∈ D,
      ∀ q ∈ boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊,
        LocalUnitPowers g (q * d)) :
    ‖(∑ j ∈ paddingBinIndices L η,
        phasedNumericalBin D (boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊)
          L η j f g l b h (X * Real.exp ((j : ℝ) * η))) -
      (totalPaddingBinMass D Q L η : ℂ) *
        (positivePrefix (phasedBasePair f g l b h) ⌊X⌋₊ / (X : ℂ))‖ ≤
      totalPaddingBinMass D Q L η * (2 * η + 1 / X) := by
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let F := positivePrefix (phasedBasePair f g l b h) ⌊X⌋₊ / (X : ℂ)
  have hm := numericalBinHarmonicMass_total D Q hD hQ L η hL
  have he : (∑ j ∈ paddingBinIndices L η,
        phasedNumericalBin D R L η j f g l b h (X * Real.exp ((j : ℝ) * η))) -
      (totalPaddingBinMass D Q L η : ℂ) * F =
      ∑ j ∈ paddingBinIndices L η,
        (phasedNumericalBin D R L η j f g l b h (X * Real.exp ((j : ℝ) * η)) -
          (numericalBinHarmonicMass D R L η j : ℂ) * F) := by
    rw [← hm]
    push_cast
    rw [sum_sub_distrib, sum_mul]
  change ‖_ - _ * F‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ j ∈ paddingBinIndices L η,
        ‖phasedNumericalBin D R L η j f g l b h (X * Real.exp ((j : ℝ) * η)) -
          (numericalBinHarmonicMass D R L η j : ℂ) * F‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ paddingBinIndices L η,
        numericalBinHarmonicMass D R L η j * (2 * η + 1 / X) :=
      sum_le_sum (fun j _ => phasedNumericalBin_error D R L η X hX hη j
        f g hf hg l b h hunit hflocal hglocal)
    _ = _ := by rw [← sum_mul, hm]

end LambertDigits.Correlation.Construction
