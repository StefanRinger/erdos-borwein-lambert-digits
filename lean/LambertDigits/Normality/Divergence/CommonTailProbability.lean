import LambertDigits.Normality.Divergence.ResidueTail
import LambertDigits.Normality.Divergence.WeightedMarkov
import LambertDigits.Normality.Divergence.SignedTailBridge

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

set_option maxHeartbeats 600000 in
/-- Paper: lem:tail (Lemma F.5), an explicit probability bound for
    all literal absolute ceiling tails on the same arithmetic source. -/
theorem activeResidueAbsoluteTailBound {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
      (D ell H : ℕ), ell + H ≤ N →
      averageAPBadProbability
        (fun _ n => ∃ e : ↥(Ioc (D / 2) D),
          (B : ℝ) ^ H ≤
            scaledForwardTail g (B : ℝ) (ceilIndex e n) (ell + H) 0) N Q ≤
        (C * (D : ℝ) ^ 2 * Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2) +
          (D : ℝ) * fractionalForwardError (B : ℝ) d.tailExponent T (2 * N)) /
          ((B : ℝ) ^ H) ^ d.tailExponent := by
  classical
  obtain ⟨C₀, T, hC₀, hT, hmoment⟩ := activeResidueTailMomentBound d hg
  have hBr : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have hB0 : (0 : ℝ) < B := lt_trans zero_lt_one hBr
  have hγ : 1 < (B : ℝ) ^ d.tailExponent :=
    Real.one_lt_rpow hBr d.tailExponent_pos
  have hγ0 : 0 < (B : ℝ) ^ d.tailExponent :=
    Real.rpow_pos_of_pos hB0 _
  have hden : 0 < 1 - ((B : ℝ) ^ d.tailExponent)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)
  let C := C₀ * ((B : ℝ) ^ d.tailExponent)⁻¹ /
    (1 - ((B : ℝ) ^ d.tailExponent)⁻¹)
  have hC : 0 < C := div_pos (mul_pos hC₀ (inv_pos.mpr hγ0)) hden
  refine ⟨C, T, hC, hT, ?_⟩
  intro N Q hQ hN D ell H hlength
  let S := residueMixtureSample N Q hQ hN
  let F : ℕ → (Σ _a : ℕ, ℕ) → ℝ :=
    fun e ω => scaledForwardTail g (B : ℝ) (ceilIndex e ω.2) (ell + H) 0
  let M := Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2)
  let E := fractionalForwardError (B : ℝ) d.tailExponent T (2 * N)
  have hE : 0 ≤ E := by
    unfold E fractionalForwardError
    apply mul_nonneg
    · positivity
    · exact natTail_nonneg (fun j => by positivity) _
  have hrow (e : ℕ) (he : e ∈ Ioc (D / 2) D) :
      (∑ ω ∈ S.s, S.w ω * (F e ω) ^ d.tailExponent) ≤ C * (e : ℝ) * M + E := by
    have he0 : 0 < e := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp he).1
    have h := hmoment hQ hN he0 (ell + H) 0 hlength (B : ℝ) hBr
    calc
      _ ≤ (C₀ * (e : ℝ) * M) *
          (((B : ℝ) ^ d.tailExponent)⁻¹) ^ (0 + 1) /
            (1 - ((B : ℝ) ^ d.tailExponent)⁻¹) + E := h
      _ = _ := by dsimp only [C]; ring
  have hsum : (∑ e ∈ Ioc (D / 2) D,
      ∑ ω ∈ S.s, S.w ω * (F e ω) ^ d.tailExponent) ≤
      C * (D : ℝ) ^ 2 * M + (D : ℝ) * E := by
    have hcap : ((Ioc (D / 2) D).card : ℝ) ≤ D := by
      exact_mod_cast (show (Ioc (D / 2) D).card ≤ D by
        simpa only [Nat.card_Ioc] using Nat.sub_le D (D / 2))
    calc
      _ ≤ ∑ e ∈ Ioc (D / 2) D, (C * (D : ℝ) * M + E) := by
        apply sum_le_sum
        intro e he
        apply (hrow e he).trans
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact_mod_cast (mem_Ioc.mp he).2
      _ = ((Ioc (D / 2) D).card : ℝ) * (C * (D : ℝ) * M + E) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (C * (D : ℝ) * M + E) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
      _ = _ := by ring
  have hMark := weighted_exists_fractionalMarkov_le S.s (Ioc (D / 2) D) S.w F
    S.w_nonneg
    (fun e _ ω _ => scaledForwardTail_nonneg g hB0.le
      (ceilIndex e ω.2) (ell + H) 0)
    (η := d.tailExponent) (δ := (B : ℝ) ^ H)
    d.tailExponent_pos (pow_pos hB0 H)
  rw [averageAPBadProbability_eq_sourceMass hQ hN]
  calc
    _ = ∑ ω ∈ S.s.filter (fun ω => ∃ e : ↥(Ioc (D / 2) D),
        (B : ℝ) ^ H ≤ F e ω), S.w ω := by
      apply sum_congr
      · ext ω
        simp only [mem_filter, S, F]
      · intro ω _
        rfl
    _ = ∑ ω ∈ S.s.filter (fun ω => ∃ e ∈ Ioc (D / 2) D,
        (B : ℝ) ^ H ≤ F e ω), S.w ω := by
      apply sum_congr
      · ext ω
        simp only [mem_filter]
        constructor
        · rintro ⟨hω, e, he⟩
          exact ⟨hω, e.val, e.property, he⟩
        · rintro ⟨hω, e, he, hF⟩
          exact ⟨hω, ⟨e, he⟩, hF⟩
      · intro ω _
        rfl
    _ ≤ (∑ e ∈ Ioc (D / 2) D,
        ∑ ω ∈ S.s, S.w ω * (F e ω) ^ d.tailExponent) /
          ((B : ℝ) ^ H) ^ d.tailExponent :=
      by
        convert hMark using 1 <;> congr 1 <;> ext ω <;> simp only [mem_filter]
    _ ≤ _ := div_le_div_of_nonneg_right hsum
      (Real.rpow_nonneg (pow_nonneg hB0.le _) _)

/-- Paper: lem:tail (Lemma F.5), an explicit probability bound for
    all actual signed ceiling remainders on the same arithmetic source. -/
theorem activeResidueCommonTailBound {a B : ℕ} (d : MStarDataDiv a)
    (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
      (D ell H : ℕ), ell + H ≤ N →
      averageAPBadProbability
        (fun _ n => ∃ e : ↥(Ioc (D / 2) D),
          1 / (B : ℝ) ^ ell ≤
            |signedSeriesFarTail g B (ceilIndex e n) (ell + H)|) N Q ≤
        (C * (D : ℝ) ^ 2 * Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2) +
          (D : ℝ) * fractionalForwardError (B : ℝ) d.tailExponent T (2 * N)) /
          ((B : ℝ) ^ H) ^ d.tailExponent := by
  obtain ⟨C, T, hC, hT, hbound⟩ := activeResidueAbsoluteTailBound d hB hg
  refine ⟨C, T, hC, hT, ?_⟩
  intro N Q hQ hN D ell H hlength
  apply le_trans ?_ (hbound hQ hN D ell H hlength)
  rw [averageAPBadProbability_eq_sourceMass hQ hN,
    averageAPBadProbability_eq_sourceMass hQ hN]
  apply sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [mem_filter] at hω ⊢
    obtain ⟨hω, e, he⟩ := hω
    exact ⟨hω, e, signedFarTail_bad_implies_scaledTail_bad d hB hg
      (ceilIndex e ω.2) ell H he⟩
  · intro ω _ _
    change 0 ≤ (1 / (Q : ℝ)) *
      (1 / ((LambertDigits.Digits.Foundation.Resonant.apClass N Q ω.1).card : ℝ))
    positivity

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.activeResidueCommonTailBound
#print axioms LambertDigits.Normality.Divergence.activeResidueCommonTailBound

#check LambertDigits.Normality.Divergence.activeResidueAbsoluteTailBound
#print axioms LambertDigits.Normality.Divergence.activeResidueAbsoluteTailBound
