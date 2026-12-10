import LambertDigits.Rates.Effective.MeanConstants
import LambertDigits.Normality.Divergence.ActiveTail
import LambertDigits.Normality.Divergence.ResidueTail

/-! # Explicit moments of the actual arithmetic tails

`thm:rate`: the unchanged finite source and ceiling-row proofs are
copied here solely to expose their constants. Every constant is defined
from the local growth data, with no witness extraction.
-/

noncomputable section
open Finset Filter Real LambertDigits.Normality.Divergence LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Rates.Effective

/-- The actual weighted forward-tail bound with specified constants. -/
theorem activeForwardTailBound_explicit {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
      (m : Ω → ℕ) (D K r H : ℕ) (N β : ℝ),
      1 ≤ N → 1 < β → (K : ℝ) ≤ 2 * N →
      (∀ ω ∈ s, 0 ≤ w ω) → (∑ ω ∈ s, w ω) ≤ 1 →
      (∀ ω ∈ s, w ω ≤ 2 / N) →
      (∀ ω ∈ s, m ω ≤ K) →
      (∀ n : ℕ, (s.filter (fun ω => m ω = n)).card ≤ D) →
      2 * r ≤ K →
      (∑ ω ∈ s, w ω * (scaledForwardTail u β (m ω) r H) ^ d.tailExponent) ≤
        (sourceMomentConstant d * (D : ℝ) * Real.exp (activeMass d.P₀ (4 * N) / 2)) *
          ((β ^ d.tailExponent)⁻¹) ^ (H + 1) /
            (1 - (β ^ d.tailExponent)⁻¹) +
          fractionalForwardError β d.tailExponent (momentConstant d) K := by
  let C := sourceMomentConstant d
  let T := momentConstant d
  have hC : 0 < C := sourceMomentConstant_pos d
  have hT : 0 < T := momentConstant_pos d
  have hpoint := coefficientMoment_linear_explicit d hu
  intro Ω s w m D K r H N β hN hβ hKN hw hwsum hwN hm hfiber hrK
  have hmoment (j : ℕ) (hj : j < K) :
      (∑ ω ∈ s, w ω * |(u (m ω + j + 1) : ℝ)| ^ d.tailExponent) ≤
        C * (D : ℝ) * Real.exp (activeMass d.P₀ (4 * N) / 2) := by
    apply activeSourceMomentBound_explicit d hu s w (fun ω => m ω + j + 1) D N hN hwN
    · intro ω hω
      apply mem_Ioc.mpr
      constructor
      · omega
      · apply (Nat.le_floor_iff (by positivity : 0 ≤ 4 * N)).mpr
        have hidx : m ω + j + 1 ≤ 2 * K := by have := hm ω hω; omega
        have hidxR : (m ω + j + 1 : ℕ) ≤ (2 : ℝ) * K := by exact_mod_cast hidx
        linarith
    · intro n _
      exact fiberBound_nat_shift s m D hfiber j n
  exact weighted_scaledForwardTail_moment_le s w hw hwsum hβ
    d.tailExponent_pos d.tailExponent_le_one hT.le (by positivity)
    u hpoint m hm hmoment hrK H

/-- The actual residue-mixture bound with specified constants. -/
theorem activeResidueTailMomentBound_explicit {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∀ {N Q : ℕ} (hQ : 0 < Q) (hN : 2 * Q ≤ N)
      {e : ℕ}, 0 < e → ∀ r H : ℕ, r ≤ N → ∀ β : ℝ, 1 < β →
      let S := residueMixtureSample N Q hQ hN
      (∑ ω ∈ S.s, S.w ω *
        (scaledForwardTail u β (ceilIndex e ω.2) r H) ^ d.tailExponent) ≤
        (sourceMomentConstant d * (e : ℝ) * Real.exp (activeMass d.P₀ (4 * (N : ℝ)) / 2)) *
          ((β ^ d.tailExponent)⁻¹) ^ (H + 1) /
            (1 - (β ^ d.tailExponent)⁻¹) +
          fractionalForwardError β d.tailExponent (momentConstant d) (2 * N) := by
  intro N Q hQ hN e he r H hr β hβ
  let S := residueMixtureSample N Q hQ hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by omega)
  exact activeForwardTailBound_explicit d hu S.s S.w (fun ω => ceilIndex e ω.2) e (2 * N) r H (N : ℝ) β
    hN1 hβ (by push_cast; rfl) S.w_nonneg S.sum_w.le
    (fun ω _ => residueMixture_weight_le hQ hN ω)
    (fun ω hω => (ceilIndex_le_index he ω.2).trans
      ((residueMixture_mem hQ hN ω).mp hω).2.1.2)
    (fun k => residueMixture_ceil_fiber_card_le hQ hN he k) (by omega)

end LambertDigits.Rates.Effective
