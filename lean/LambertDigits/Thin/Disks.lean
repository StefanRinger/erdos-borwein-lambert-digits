import LambertDigits.Thin.DisksReconstruction
import LambertDigits.Thin.Assumptions

/-! # Lemma in full

The order of quantification is Y, then H, then M, then T. In particular,
no endpoint T common to different moduli is assumed. The finite good
choice is made only after all parameters have been fixed.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The truncation parameter is chosen after Y and the actual window I. -/
theorem exists_slice_cutoff {c : ℕ → ℤ} (hc : IsThin c)
    {Y : ℝ} (hY : 1 ≤ Y) {I : ℕ} (hI : 1 ≤ I) :
    ∃ H : ℕ, 3 * Y ≤ H ∧ thinTailMass c H ≤ 1 / (384 * Y * I) := by
  have hε : (0 : ℝ) < 1 / (384 * Y * I) := by positivity
  have hsmall := (thinTailMass_tendsto hc).eventually (gt_mem_nhds hε)
  obtain ⟨H₁, hH₁⟩ := exists_nat_ge (3 * Y)
  obtain ⟨H, hH, hs⟩ := ((eventually_ge_atTop H₁).and hsmall).exists
  exact ⟨H, hH₁.trans (by exact_mod_cast hH), hs.le⟩

/-- Lemma for arbitrary integer coefficients.
-/
theorem lemma_9_11 : Lemma911 := by
  intro B q r c hB hq hc hx
  let η := reciprocalCoeffMass c
  have heta : 0 ≤ η := reciprocalCoeffMass_nonneg c
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  obtain ⟨Y₀, hY₀, hshort⟩ := sliceWindowLength_eventually_short hB q heta
  refine ⟨Y₀, hY₀, ?_⟩
  intro Y hY m p v hm hmY hp hv hmv hlarge
  let i₀ := sliceFirstIndex B q η Y
  let I := sliceWindowLength B q η Y
  have hY1 : 1 ≤ Y := hY₀.trans hY
  have hi₀ : 1 ≤ i₀ := (sliceFirstIndex_spec hB q η Y).1
  have hwindow : (I : ℝ) + 2 ≤ 2 * Y := hshort Y hY
  have hlarge' : 32 * I ≤ p ^ v := hlarge
  obtain ⟨hi₀Ilt, hIp, hi₀m⟩ := slice_center_bounds hB (by omega : 0 < m) hp hmv hlarge'
  have hi₀I : i₀ ≤ I := hi₀Ilt.le
  have hI : 1 ≤ I := hi₀.trans hi₀I
  let N := m - i₀
  have hNm : N ≤ m := Nat.sub_le _ _
  have hNmcenter : N + i₀ = m := Nat.sub_add_cancel hi₀m
  have hmdiv : p ^ v ∣ N + i₀ := by
    rw [hNmcenter]
    exact (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr hmv.ge
  obtain ⟨H, hH, htail⟩ := exists_slice_cutoff hc hY1 hI
  let M := sliceModulus p v H
  have hH3 : 3 ≤ H := by
    have : (3 : ℝ) ≤ H := by linarith
    exact_mod_cast this
  have hMgt : 3 * Y < M := sliceModulus_gt_three_mul hp v hY1 hH
  have hM : 1 ≤ M := by exact (sliceModulus_pos hp v H)
  have hmM : m ≤ M := by
    have : (m : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hmH : m ≤ H := by
    have : (m : ℝ) ≤ H := by linarith
    exact_mod_cast this
  obtain ⟨T, hT, hprefix⟩ := exists_slice_progression_length hc hM hI
  have hT0 : 0 < T := by nlinarith
  have hMTM : M ≤ T * M := by nlinarith
  have hNbound (i : ℕ) (hi : i ∈ Icc (1 : ℕ) I) : ((N + i : ℕ) : ℝ) ≤ 3 * Y := by
    have hiR : (i : ℝ) ≤ I := by exact_mod_cast (mem_Icc.mp hi).2
    have hNmR : (N : ℝ) ≤ m := by exact_mod_cast hNm
    push_cast
    linarith
  have hend (i : ℕ) (hi : i ∈ Icc (1 : ℕ) I) : N + i + T * M ≤ 3 * T * M := by
    have hnM : N + i ≤ M := by
      have : ((N + i : ℕ) : ℝ) ≤ M := (hNbound i hi).trans hMgt.le
      exact_mod_cast this
    nlinarith
  have hmean := sliceTailError_mean_le_window hB hq hc hNm hmY hmM hM
    hwindow hT hp.two_le hprefix
  obtain ⟨t, ht, htP, htLarge, htTail⟩ := exists_good_slice_translation
    hB hq hc hp hv hi₀ hi₀I hY1 hlarge' hT hmdiv hNbound hend hprefix htail hmean
  obtain ⟨htn, htT, hptn, ht0⟩ := nonMultipleSample_toNat ht
  have hcut (i : ℕ) (hi : i ∈ Icc (1 : ℕ) I) :
      ∀ a : ℕ, H < a → a ∣ N + i + t.toNat * M → c a = 0 :=
    not_mem_sliceLargeBad_cutoff ht htLarge hi
  have hcenterCut : ∀ a : ℕ, H < a → a ∣ m + t.toNat * M → c a = 0 := by
    simpa only [hNmcenter] using hcut i₀ (mem_Icc.mpr ⟨hi₀, hi₀I⟩)
  have hcenterRaw := sliceModulus_center_sum hp hv (by omega : 0 < m) hmv hmH htn hptn hcenterCut
  have hcenter : LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i₀) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + t.toNat * M + i₀) = sliceSum c p v m := by
    have he : N + t.toNat * M + i₀ = m + t.toNat * M := by omega
    simpa only [LambertDigits.Pisot.Geometry.fullDivisorSum, hNmcenter, he] using hcenterRaw
  have heq (i : ℕ) (hi : i ∈ Icc (1 : ℕ) I) (hii₀ : i ≠ i₀) :
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i) =
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + t.toNat * M) := by
    have hnH : N + i ≤ H := by
      have : ((N + i : ℕ) : ℝ) ≤ H := (hNbound i hi).trans hH
      exact_mod_cast this
    have hpGood := not_mem_slicePBad_offcenter ht htP hi hii₀
    exact sliceModulus_offcenter_sum hp hv (by omega : 0 < m) hmv hi₀m hi₀I
      (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hii₀ hIp hnH hpGood (hcut i hi)
  have hcenterSmall : |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i₀) -
      LambertDigits.Pisot.Geometry.fullDivisorSum c (N + t.toNat * M + i₀) : ℤ) : ℝ)| <
        (B : ℝ) ^ i₀ / (2 * q) := by
    rw [hcenter]
    calc
      _ ≤ η * m := abs_sliceSum_le_mass_mul hc p v m
      _ ≤ η * Y := mul_le_mul_of_nonneg_left hmY heta
      _ < _ := by
        apply (lt_div_iff₀ (show (0 : ℝ) < 2 * q by positivity)).mpr
        nlinarith only [(sliceFirstIndex_spec hB q η Y).2]
  have htailGood : sliceTailError B c N M I t < 1 / (B : ℝ) ^ i₀ / (2 * q) := by
    apply lt_of_not_ge
    intro h
    exact htTail (mem_filter.mpr ⟨ht, h⟩)
  have hother : (∑' j : ℕ, if j + 1 = i₀ then 0 else
      |((LambertDigits.Pisot.Geometry.fullDivisorSum c (N + (j + 1)) -
        LambertDigits.Pisot.Geometry.fullDivisorSum c (N + t.toNat * M + (j + 1)) : ℤ) : ℝ)| /
          (B : ℝ) ^ (j + 1)) < 1 / (B : ℝ) ^ i₀ / q := by
    rw [other_window_sum_eq_sliceTailError hB hc hi₀I t heq]
    apply htailGood.trans_le
    apply div_le_div_of_nonneg_left (by positivity) hqR
    nlinarith
  have hequal := lemma_9_10 hB hq hc r hx N (N + t.toNat * M) hi₀ hcenterSmall hother
  rw [hequal, sub_self] at hcenter
  exact hcenter.symm

#print axioms lemma_9_11

end LambertDigits.Thin
