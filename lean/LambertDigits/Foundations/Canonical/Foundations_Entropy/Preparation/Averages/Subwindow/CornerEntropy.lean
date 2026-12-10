import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.CornerLaw
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Mixture

/-! # Entropy after averaging the residue classes

The explicit corner-law comparison is uniform over every corner and atom.
Finite entropy continuity therefore has one sample threshold for the whole
corner vector. Concavity of the residue mixture and coordinate subadditivity
then yield the long-word scale average in Theorem.
-/

open Finset Real Filter
open scoped Topology

namespace LambertDigits.Averages

/-- The averaged corner entropies approach the genuine dyadic word entropies,
uniformly over the finite corner set.
-/
theorem eventually_cornerEntropy_close {B L D W ℓ : ℕ} (hB : 0 < B)
    (hL : 0 < L) (hℓ : 1 ≤ ℓ)
    (hdiv : ∀ c : SubwindowCorner D W ℓ, c.divisor ∣ L)
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ hN : 2 * (L : ℝ) ≤ N,
      ∀ c : SubwindowCorner D W ℓ,
        |(progressionMixture N L hL hN).H
            (fun p => cornerCode B α c p.1.val p.2) -
          blockEntropy B ℓ (dyadicFreq B ℓ α (N / c.divisor))| ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := Sample.exists_delta_H_nat_of_law_close
    (ι := Σ _s : Fin L, ℤ) (κ := ℕ) (K := B ^ ℓ) hε
  let E : ℝ := 2 * ((L : ℝ) + 1) + 8 * (D + W)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (2 * (D : ℝ)), eventually_ge_atTop (E / δ)]
    with N hN2 hND hlarge
  intro hN c
  have hNpos : 0 < N := by linarith
  have hdpos : (0 : ℝ) < c.divisor := by exact_mod_cast c.divisor_pos
  have hdle : (c.divisor : ℝ) ≤ D := by exact_mod_cast c.divisor_le
  have hNd : 2 ≤ N / c.divisor := by
    rw [le_div_iff₀ hdpos]
    linarith
  have herr : E / N ≤ δ := by
    rw [div_le_iff₀ hNpos]
    have h := (div_le_iff₀ hδ).mp hlarge
    nlinarith
  rw [blockEntropy_dyadicFreq_eq hB ℓ α (N / c.divisor) (by linarith)]
  apply hcont
  · exact fun p _ => wordCode_lt hB ℓ _
  · exact fun n _ => wordCode_lt hB ℓ _
  · intro v _
    rw [dyadicSample_law_wordCode]
    exact (abs_cornerCode_law_sub_dyadicFreq_le hL hN hN2 hℓ c
      (hdiv c) hNd B α v).trans herr

/-- A common entropy lower bound on the true vector in every residue class
passes to the sum of genuine dyadic corner entropies, with an arbitrarily
small error per corner.
-/
theorem eventually_sum_cornerEntropy_ge {B L D W ℓ : ℕ} (hB : 0 < B)
    (hL : 0 < L) (hℓ : 1 ≤ ℓ)
    (hdiv : ∀ c : SubwindowCorner D W ℓ, c.divisor ∣ L)
    (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ hN : 2 * (L : ℝ) ≤ N, ∀ A : ℝ,
      (∀ s : Fin L, A ≤ (progressionSample N L s.val hL hN).H
        (fun n j => cornerCode B α (subwindowCornerEquiv D W ℓ j) s.val n)) →
      A ≤ (∑ c : SubwindowCorner D W ℓ,
        blockEntropy B ℓ (dyadicFreq B ℓ α (N / c.divisor))) +
          (subwindowCornerCount D W ℓ : ℝ) * ε := by
  filter_upwards [eventually_cornerEntropy_close hB hL hℓ hdiv α hε]
    with N hclose
  intro hN A hclass
  let X : (Σ _s : Fin L, ℤ) → Fin (subwindowCornerCount D W ℓ) → ℕ :=
    fun p j => cornerCode B α (subwindowCornerEquiv D W ℓ j) p.1.val p.2
  have hmix : A ≤ (progressionMixture N L hL hN).H X := by
    apply Sample.H_mixture_ge_of_component_lower
    intro s _
    exact hclass s
  have hpi := (progressionMixture N L hL hN).H_pi_le_sum_bits X
  have hbound : (∑ j : Fin (subwindowCornerCount D W ℓ),
      (progressionMixture N L hL hN).H (fun p => X p j)) ≤
      ∑ j : Fin (subwindowCornerCount D W ℓ),
        (blockEntropy B ℓ (dyadicFreq B ℓ α
          (N / (subwindowCornerEquiv D W ℓ j).divisor)) + ε) := by
    apply sum_le_sum
    intro j _
    have h := (abs_le.mp (hclose hN (subwindowCornerEquiv D W ℓ j))).2
    simpa only [add_comm] using (sub_le_iff_le_add.mp h)
  have heq : (∑ j : Fin (subwindowCornerCount D W ℓ),
      blockEntropy B ℓ (dyadicFreq B ℓ α
        (N / (subwindowCornerEquiv D W ℓ j).divisor))) =
      ∑ c : SubwindowCorner D W ℓ,
        blockEntropy B ℓ (dyadicFreq B ℓ α (N / c.divisor)) :=
    Fintype.sum_equiv (subwindowCornerEquiv D W ℓ) _ _ (fun _ => rfl)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, heq] at hbound
  exact hmix.trans (hpi.trans hbound)

/-- Summing a function of the dilation over the corner set repeats it exactly
`t_max(d)` times; these multiplicities are the explicit weights of Theorem.
-/
theorem sum_corner_divisor (D W ℓ : ℕ) (F : ℕ → ℝ) :
    (∑ c : SubwindowCorner D W ℓ, F c.divisor) =
      ∑ d : Fin D, (subwindowBlockCount W ℓ (d.val + 1) : ℝ) * F (d.val + 1) := by
  rw [Fintype.sum_sigma]
  simp only [SubwindowCorner.divisor, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end LambertDigits.Averages
