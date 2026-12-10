import LambertDigits.Normality.Divergence.ForwardTail
import LambertDigits.Normality.Divergence.SourceMoment
import LambertDigits.Normality.Divergence.MomentGrowth

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:tail (Lemma F.5): translation of a
    natural index cannot enlarge a fiber. -/
theorem fiberBound_nat_shift {Ω : Type*} (s : Finset Ω) (m : Ω → ℕ)
    (D : ℕ) (hfiber : ∀ n : ℕ, (s.filter (fun ω => m ω = n)).card ≤ D)
    (j n : ℕ) :
    (s.filter (fun ω => m ω + j + 1 = n)).card ≤ D := by
  have hsub : s.filter (fun ω => m ω + j + 1 = n) ⊆
      s.filter (fun ω => m ω = n - (j + 1)) := by
    intro ω hω
    obtain ⟨hω, heq⟩ := mem_filter.mp hω
    exact mem_filter.mpr ⟨hω, by omega⟩
  exact (card_le_card hsub).trans (hfiber _)

/-- Paper: lem:tail (Lemma F.5), the actual scaled infinite forward
    tail with the active mass at four times the actual source scale. -/
theorem activeForwardTailBound {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
      (m : Ω → ℕ) (D K r H : ℕ) (N β : ℝ),
      1 ≤ N → 1 < β → (K : ℝ) ≤ 2 * N →
      (∀ ω ∈ s, 0 ≤ w ω) → (∑ ω ∈ s, w ω) ≤ 1 →
      (∀ ω ∈ s, w ω ≤ 2 / N) →
      (∀ ω ∈ s, m ω ≤ K) →
      (∀ n : ℕ, (s.filter (fun ω => m ω = n)).card ≤ D) →
      2 * r ≤ K →
      (∑ ω ∈ s, w ω * (scaledForwardTail u β (m ω) r H) ^ d.tailExponent) ≤
        (C * (D : ℝ) * Real.exp (activeMass d.P₀ (4 * N) / 2)) *
          ((β ^ d.tailExponent)⁻¹) ^ (H + 1) /
            (1 - (β ^ d.tailExponent)⁻¹) +
          fractionalForwardError β d.tailExponent T K := by
  obtain ⟨C, hC, hsource⟩ := activeSourceMomentBound d hu
  obtain ⟨T, hT, hpoint⟩ := activeMomentPointwiseBound d hu
  refine ⟨C, T, hC, hT, ?_⟩
  intro Ω s w m D K r H N β hN hβ hKN hw hwsum hwN hm hfiber hrK
  have hmoment (j : ℕ) (hj : j < K) :
      (∑ ω ∈ s, w ω * |(u (m ω + j + 1) : ℝ)| ^ d.tailExponent) ≤
        C * (D : ℝ) * Real.exp (activeMass d.P₀ (4 * N) / 2) := by
    apply hsource s w (fun ω => m ω + j + 1) D N hN hwN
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

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.fiberBound_nat_shift
#print axioms LambertDigits.Normality.Divergence.fiberBound_nat_shift
#check LambertDigits.Normality.Divergence.activeForwardTailBound
#print axioms LambertDigits.Normality.Divergence.activeForwardTailBound
