import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.NaturalDyadic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Basic.Words

/-! # Reducing long dyadic words to short words

Lemma applies to the mixture of shifted laws. Its distance from the original
dyadic law is an explicit boundary error, so finite entropy continuity gives the
short-word inequality used in Theorem and Proposition.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- Averaging the first `ℓ` shifted dyadic laws changes each atom by at most
`8ℓ/N`, uniformly in the observed sequence. -/
theorem abs_dyadic_uniformShift_law_sub_le {α : Type*} [DecidableEq α]
    {N : ℝ} (hN : 2 ≤ N) {ℓ : ℕ} (hℓ : 0 < ℓ) (X : ℕ → α) (v : α) :
    |((dyadicSample N (by linarith)).uniformExtension ℓ hℓ).law
        (fun p => X (p.1 + p.2.val)) v - (dyadicSample N (by linarith)).law X v| ≤
      8 * (ℓ : ℝ) / N := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hNpos : 0 < N := by linarith
  let S := dyadicSample N (by linarith : 1 ≤ N)
  have hdecomp : ((∑ j : Fin ℓ, S.law (fun n => X (n + j.val)) v) / ℓ - S.law X v) =
      (∑ j : Fin ℓ, (S.law (fun n => X (n + j.val)) v - S.law X v)) / ℓ := by
    rw [sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [Sample.uniformExtension_law, hdecomp, abs_div, abs_of_pos hℓR]
  calc _ ≤ (∑ j : Fin ℓ, |S.law (fun n => X (n + j.val)) v - S.law X v|) / ℓ :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hℓR.le
    _ ≤ (∑ _j : Fin ℓ, 8 * (ℓ : ℝ) / N) / ℓ := by
      apply div_le_div_of_nonneg_right _ hℓR.le
      apply sum_le_sum
      intro j _
      calc _ ≤ 8 * (j.val : ℝ) / N := abs_dyadicSample_law_shift_sub_le hN j.val X v
        _ ≤ _ := by gcongr; exact_mod_cast j.isLt.le
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- Uniform finite-word entropy continuity removes the averaged-shift sample,
with a threshold that depends only on the fixed alphabet, shift count and tolerance. -/
theorem eventually_dyadic_uniformShift_entropy_close {B ℓ r : ℕ}
    (hB : 0 < B) (hℓ : 0 < ℓ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ hN : 2 ≤ N,
      |((dyadicSample N (by linarith)).uniformExtension ℓ hℓ).H
          (fun p => wordCode B r ((B : ℝ) ^ (p.1 + p.2.val) * α)) -
        blockEntropy B r (dyadicFreq B r α N)| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := Sample.exists_delta_H_nat_of_law_close
    (ι := ℕ × Fin ℓ) (κ := ℕ) (K := B ^ r) hε
  filter_upwards [eventually_ge_atTop (8 * (ℓ : ℝ) / δ)] with N hlarge
  intro hN
  have hNpos : 0 < N := by linarith
  have hbound : 8 * (ℓ : ℝ) / N ≤ δ := by
    rw [div_le_iff₀ hNpos]
    have h := (div_le_iff₀ hδ).mp hlarge
    nlinarith
  rw [blockEntropy_dyadicFreq_eq hB r α N (by linarith)]
  apply hcont
  · exact fun p _ => wordCode_lt hB r _
  · exact fun n _ => wordCode_lt hB r _
  · intro v _
    exact (abs_dyadic_uniformShift_law_sub_le hN hℓ
      (fun n => wordCode B r ((B : ℝ) ^ n * α)) v).trans hbound

/-- The dyadic short-word entropy inequality used in Theorem and
Proposition, with the paper's exact boundary coefficient and an arbitrarily
small error after the real sample threshold.
-/
theorem eventually_dyadic_wordEntropy_lower {B ℓ r : ℕ} (hB : 2 ≤ B)
    (hr : 0 < r) (hrℓ : r ≤ ℓ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      (r : ℝ) / ℓ * blockEntropy B ℓ (dyadicFreq B ℓ α N) -
        2 * (r : ℝ) ^ 2 * logb 2 B / ℓ - ε ≤
          blockEntropy B r (dyadicFreq B r α N) := by
  have hB0 : 0 < B := by omega
  have hℓ := hr.trans_le hrℓ
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_dyadic_uniformShift_entropy_close (r := r) hB0 hℓ α hε] with N hN hc
  have h := (dyadicSample N (by linarith)).wordCode_entropy_ge_uniformShift
    hB hr hrℓ (fun n => (B : ℝ) ^ n * α)
  have hcodes : (fun p : ℕ × Fin ℓ => wordCode B r
      ((B : ℝ) ^ p.2.val * ((B : ℝ) ^ p.1 * α))) =
      (fun p => wordCode B r ((B : ℝ) ^ (p.1 + p.2.val) * α)) := by
    funext p
    congr 1
    rw [pow_add]
    ring
  rw [hcodes, ← blockEntropy_dyadicFreq_eq hB0 ℓ α N (by linarith)] at h
  have hc' := (abs_le.mp (hc hN)).2
  linarith

end LambertDigits.Averages
