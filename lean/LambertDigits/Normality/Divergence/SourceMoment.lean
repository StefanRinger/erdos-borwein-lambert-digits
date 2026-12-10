import LambertDigits.Normality.Divergence.ActiveMean

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Auxiliary lemma for Paper: lem:tail (Lemma F.5): grouping a finite
    nonnegative moment by fibers of a map. -/
theorem sum_comp_le_of_fiberBound {Ω : Type*} (s : Finset Ω)
    (t : Finset ℕ) (m : Ω → ℕ) (F : ℕ → ℝ) (D : ℕ)
    (hF : ∀ n ∈ t, 0 ≤ F n)
    (hm : ∀ ω ∈ s, m ω ∈ t)
    (hfiber : ∀ n ∈ t, (s.filter (fun ω => m ω = n)).card ≤ D) :
    (∑ ω ∈ s, F (m ω)) ≤ (D : ℝ) * ∑ n ∈ t, F n := by
  rw [← sum_fiberwise_of_maps_to' hm F, mul_sum]
  apply sum_le_sum
  intro n hn
  simpa only [sum_const, nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right
      (show ((s.filter (fun ω => m ω = n)).card : ℝ) ≤ (D : ℝ) by
        exact_mod_cast hfiber n hn) (hF n hn)

/-- Auxiliary lemma for Paper: lem:tail (Lemma F.5): a bounded weight
    and bounded fibers convert a source moment into a prefix moment. -/
theorem weighted_sum_comp_le_of_fiberBound {Ω : Type*} (s : Finset Ω)
    (t : Finset ℕ) (w : Ω → ℝ) (m : Ω → ℕ) (F : ℕ → ℝ)
    (D : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hF : ∀ n ∈ t, 0 ≤ F n)
    (hw : ∀ ω ∈ s, w ω ≤ W)
    (hm : ∀ ω ∈ s, m ω ∈ t)
    (hfiber : ∀ n ∈ t, (s.filter (fun ω => m ω = n)).card ≤ D) :
    (∑ ω ∈ s, w ω * F (m ω)) ≤
      W * (D : ℝ) * ∑ n ∈ t, F n := by
  calc
    _ ≤ ∑ ω ∈ s, W * F (m ω) := by
      apply sum_le_sum
      intro ω hω
      exact mul_le_mul_of_nonneg_right (hw ω hω) (hF _ (hm ω hω))
    _ = W * ∑ ω ∈ s, F (m ω) := (mul_sum _ _ _).symm
    _ ≤ W * ((D : ℝ) * ∑ n ∈ t, F n) :=
      mul_le_mul_of_nonneg_left
        (sum_comp_le_of_fiberBound s t m F D hF hm hfiber) hW
    _ = _ := by ring

/-- Paper: lem:tail (Lemma F.5), finite source-moment estimate from
    Lemma with the actual active mass at four times the sample scale.
-/
theorem activeSourceMomentBound {a : ℕ} (d : MStarDataDiv a)
    {u : ℕ → ℤ} (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
      (m : Ω → ℕ) (D : ℕ) (N : ℝ), 1 ≤ N →
      (∀ ω ∈ s, w ω ≤ 2 / N) →
      (∀ ω ∈ s, m ω ∈ Finset.Ioc 0 ⌊4 * N⌋₊) →
      (∀ n ∈ Finset.Ioc 0 ⌊4 * N⌋₊,
        (s.filter (fun ω => m ω = n)).card ≤ D) →
      (∑ ω ∈ s, w ω * |(u (m ω) : ℝ)| ^ d.tailExponent) ≤
        C * (D : ℝ) * Real.exp (activeMass d.P₀ (4 * N) / 2) := by
  obtain ⟨C, hC, hmean⟩ := activeMeanBound_of_representation d hu
  refine ⟨8 * C, by positivity, ?_⟩
  intro Ω s w m D N hN hw hm hfiber
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hmean4 := hmean (4 * N) (by linarith)
  calc
    _ ≤ (2 / N) * (D : ℝ) *
        ∑ n ∈ Ioc 0 ⌊4 * N⌋₊, |(u n : ℝ)| ^ d.tailExponent :=
      weighted_sum_comp_le_of_fiberBound s _ w m _ D
        (by positivity) (fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
        hw hm hfiber
    _ ≤ (2 / N) * (D : ℝ) *
        (C * (4 * N) * Real.exp (activeMass d.P₀ (4 * N) / 2)) :=
      mul_le_mul_of_nonneg_left hmean4 (by positivity)
    _ = _ := by field_simp; ring

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.sum_comp_le_of_fiberBound
#print axioms LambertDigits.Normality.Divergence.sum_comp_le_of_fiberBound
#check LambertDigits.Normality.Divergence.weighted_sum_comp_le_of_fiberBound
#print axioms LambertDigits.Normality.Divergence.weighted_sum_comp_le_of_fiberBound
#check LambertDigits.Normality.Divergence.activeSourceMomentBound
#print axioms LambertDigits.Normality.Divergence.activeSourceMomentBound
