import LambertDigits.Resonance.Geometry.Converse.CoverageExpectation

/-!
# First and second moments of the actual finite occupancy indicators

The variance bound is derived from the same coordinate and pair events.
It will be applied to the full Poisson product marginal, never to a law
conditioned on the remainder mask.
-/

noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

variable {Ω ι : Type*} [DecidableEq ι]

def eventSites (S : Finset ι) (E : ι → Set Ω) (ω : Ω) : Finset ι :=
  S.filter (fun i => ω ∈ E i)

theorem eventSites_mean {w : Ω → ℝ} (hs : Summable w) (S : Finset ι)
    (E : ι → Set Ω) :
    HasSum (fun ω => w ω * ((eventSites S E ω).card : ℝ))
      (∑ i ∈ S, weightedEventMass w (E i)) := by
  have h := coverage_hasSum_card w hs S (eventSites S E) (fun ω => filter_subset _ _)
  convert h using 1
  apply sum_congr rfl
  intro i hi
  congr 1
  ext ω
  simp only [eventSites, mem_filter, hi, true_and, Set.mem_setOf_eq]

theorem eventSites_second_moment {w : Ω → ℝ} (hs : Summable w) (S : Finset ι)
    (E : ι → Set Ω)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      weightedEventMass w (E i ∩ E j) = weightedEventMass w (E i) * weightedEventMass w (E j)) :
    ∃ V : ℝ, HasSum (fun ω => w ω * ((eventSites S E ω).card : ℝ)^2) V ∧
      V ≤ (∑ i ∈ S, weightedEventMass w (E i))^2 + ∑ i ∈ S, weightedEventMass w (E i) := by
  let R := eventSites S E
  let M := ∑ i ∈ S, weightedEventMass w (E i)
  let V := ∑ ij ∈ S ×ˢ S, weightedEventMass w {ω | ij ∈ R ω ×ˢ R ω}
  have hsum := coverage_hasSum_card w hs (S ×ˢ S) (fun ω => R ω ×ˢ R ω)
    (fun ω => product_subset_product (filter_subset _ _) (filter_subset _ _))
  refine ⟨V, ?_, ?_⟩
  · simpa only [card_product, Nat.cast_mul, pow_two] using hsum
  · have hpairbound (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
        weightedEventMass w {ω | (i, j) ∈ R ω ×ˢ R ω} ≤
          weightedEventMass w (E i) * weightedEventMass w (E j) +
            (if i = j then weightedEventMass w (E i) else 0) := by
      have hevent : {ω | (i, j) ∈ R ω ×ˢ R ω} = E i ∩ E j := by
        ext ω
        simp only [R, eventSites, mem_product, mem_filter, hi, hj, true_and,
          Set.mem_setOf_eq, Set.mem_inter_iff]
      rw [hevent]
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl, Set.inter_self]
        nlinarith [sq_nonneg (weightedEventMass w (E i))]
      · rw [if_neg hij, hpair i hi j hj hij, add_zero]
    have hrows (i : ι) (hi : i ∈ S) :
        (∑ j ∈ S, (weightedEventMass w (E i) * weightedEventMass w (E j) +
          (if i = j then weightedEventMass w (E i) else 0))) =
          weightedEventMass w (E i) * M + weightedEventMass w (E i) := by
      rw [sum_add_distrib, ← mul_sum]
      simp [M, hi]
    dsimp only [V]
    rw [sum_product]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S,
          (weightedEventMass w (E i) * weightedEventMass w (E j) +
            (if i = j then weightedEventMass w (E i) else 0)) :=
        sum_le_sum (fun i hi => sum_le_sum (fun j hj => hpairbound i hi j hj))
      _ = ∑ i ∈ S, (weightedEventMass w (E i) * M + weightedEventMass w (E i)) :=
        sum_congr rfl hrows
      _ = M^2 + M := by rw [sum_add_distrib, ← sum_mul]; ring

/-- Chebyshev for these finite hit counts, proved from their actual first
and pair masses. No variance or probability lower bound is assumed. -/
theorem eventSites_lower_tail {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hs : HasSum w 1) (S : Finset ι) (E : ι → Set Ω)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      weightedEventMass w (E i ∩ E j) = weightedEventMass w (E i) * weightedEventMass w (E j))
    (hM : 0 < ∑ i ∈ S, weightedEventMass w (E i)) :
    weightedEventMass w {ω | ((eventSites S E ω).card : ℝ) <
        (∑ i ∈ S, weightedEventMass w (E i)) / 2} ≤
      4 / (∑ i ∈ S, weightedEventMass w (E i)) := by
  let M := ∑ i ∈ S, weightedEventMass w (E i)
  let N := fun ω => ((eventSites S E ω).card : ℝ)
  let Bad : Set Ω := {ω | N ω < M / 2}
  have hmean := eventSites_mean hs.summable S E
  obtain ⟨V, hsecond, hV⟩ := eventSites_second_moment hs.summable S E hpair
  have hvar : HasSum (fun ω => w ω * (N ω - M)^2) (V - 2 * M * M + M^2) := by
    have htmp := (hsecond.sub (hmean.mul_left (2 * M))).add (hs.mul_right (M^2))
    have hconst : V - 2 * M * (∑ i ∈ S, weightedEventMass w (E i)) + 1 * M^2 =
        V - 2 * M * M + M^2 := by dsimp [M]; ring
    rw [hconst] at htmp
    apply htmp.congr_fun
    intro ω
    dsimp [N]
    ring
  have hvarle : V - 2 * M * M + M^2 ≤ M := by
    change V ≤ M^2 + M at hV
    nlinarith
  have hpoint : ∀ ω, Bad.indicator w ω * (M^2 / 4) ≤ w ω * (N ω - M)^2 := by
    intro ω
    by_cases hb : ω ∈ Bad
    · rw [Set.indicator_of_mem hb]
      apply mul_le_mul_of_nonneg_left _ (hw ω)
      have hb' : N ω < M / 2 := hb
      have hp := mul_nonneg (show 0 ≤ M / 2 - N ω by linarith)
        (show 0 ≤ 3 * M / 2 - N ω by change 0 < M at hM; linarith)
      nlinarith
    · rw [Set.indicator_of_notMem hb, zero_mul]
      exact mul_nonneg (hw ω) (sq_nonneg _)
  have hleft := (hs.summable.indicator Bad).hasSum.mul_right (M^2 / 4)
  have hsum := Summable.tsum_le_tsum hpoint hleft.summable hvar.summable
  rw [hleft.tsum_eq, hvar.tsum_eq] at hsum
  have hbound : weightedEventMass w Bad * (M^2 / 4) ≤ M := hsum.trans hvarle
  change weightedEventMass w Bad ≤ 4 / M
  apply (le_div_iff₀ hM).mpr
  apply (mul_le_mul_iff_right₀ hM).mp
  nlinarith

#print axioms eventSites_lower_tail

end LambertDigits.Resonance.Geometry.Converse
