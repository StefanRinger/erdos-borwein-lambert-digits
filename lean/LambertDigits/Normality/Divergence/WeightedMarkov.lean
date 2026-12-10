import LambertDigits.Normality.Divergence.FractionalTail

noncomputable section
open Finset
open scoped Classical BigOperators

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:tail (Lemma F.5), fractional Markov for the actual
    finite weights and a weak exceedance event. -/
theorem weighted_fractionalMarkov_le {Ω : Type*} (s : Finset Ω)
    (w F : Ω → ℝ) (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (hF : ∀ ω ∈ s, 0 ≤ F ω) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    (∑ ω ∈ s.filter (fun ω => δ ≤ F ω), w ω) ≤
      (∑ ω ∈ s, w ω * (F ω) ^ η) / δ ^ η := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr
  calc
    _ = ∑ ω ∈ s.filter (fun ω => δ ≤ F ω), w ω * δ ^ η := sum_mul _ _ _
    _ ≤ ∑ ω ∈ s.filter (fun ω => δ ≤ F ω), w ω * (F ω) ^ η := by
      apply sum_le_sum
      intro ω hω
      obtain ⟨hω, hδF⟩ := mem_filter.mp hω
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hδ.le hδF hη.le) (hw ω hω)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun ω hω _ => mul_nonneg (hw ω hω) (Real.rpow_nonneg (hF ω hω) _))

/-- Paper: lem:tail (Lemma F.5), union bound on the same finite source,
    with no independence assumption. -/
theorem weighted_union_bound {Ω I : Type*} (s : Finset Ω) (t : Finset I)
    (w : Ω → ℝ) (hw : ∀ ω ∈ s, 0 ≤ w ω) (E : I → Ω → Prop) :
    (∑ ω ∈ s.filter (fun ω => ∃ i ∈ t, E i ω), w ω) ≤
      ∑ i ∈ t, ∑ ω ∈ s.filter (E i), w ω := by
  simp only [sum_filter]
  have hpoint (ω : Ω) (hω : ω ∈ s) :
      (if ∃ i ∈ t, E i ω then w ω else 0) ≤
        ∑ i ∈ t, if E i ω then w ω else 0 := by
    by_cases h : ∃ i ∈ t, E i ω
    · rw [if_pos h]
      obtain ⟨i, hi, hE⟩ := h
      calc
        w ω = (if E i ω then w ω else 0) := (if_pos hE).symm
        _ ≤ ∑ i ∈ t, if E i ω then w ω else 0 :=
          single_le_sum (f := fun i => if E i ω then w ω else 0)
            (fun i _ => by split_ifs; exact hw ω hω; exact le_rfl) hi
    · rw [if_neg h]
      exact sum_nonneg (fun i _ => by split_ifs; exact hw ω hω; exact le_rfl)
  calc
    _ ≤ ∑ ω ∈ s, ∑ i ∈ t, if E i ω then w ω else 0 :=
      sum_le_sum hpoint
    _ = _ := sum_comm

/-- Paper: lem:tail (Lemma F.5), simultaneous fractional Markov on
    one source and an arbitrary finite dilation set. -/
theorem weighted_exists_fractionalMarkov_le {Ω I : Type*}
    (s : Finset Ω) (t : Finset I) (w : Ω → ℝ) (F : I → Ω → ℝ)
    (hw : ∀ ω ∈ s, 0 ≤ w ω)
    (hF : ∀ i ∈ t, ∀ ω ∈ s, 0 ≤ F i ω)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    (∑ ω ∈ s.filter (fun ω => ∃ i ∈ t, δ ≤ F i ω), w ω) ≤
      (∑ i ∈ t, ∑ ω ∈ s, w ω * (F i ω) ^ η) / δ ^ η := by
  calc
    _ ≤ ∑ i ∈ t, ∑ ω ∈ s.filter (fun ω => δ ≤ F i ω), w ω :=
      weighted_union_bound s t w hw _
    _ ≤ ∑ i ∈ t, (∑ ω ∈ s, w ω * (F i ω) ^ η) / δ ^ η :=
      sum_le_sum (fun i hi => weighted_fractionalMarkov_le s w (F i) hw (hF i hi) hη hδ)
    _ = _ := (sum_div _ _ _).symm

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.weighted_fractionalMarkov_le
#print axioms LambertDigits.Normality.Divergence.weighted_fractionalMarkov_le
#check LambertDigits.Normality.Divergence.weighted_union_bound
#print axioms LambertDigits.Normality.Divergence.weighted_union_bound
#check LambertDigits.Normality.Divergence.weighted_exists_fractionalMarkov_le
#print axioms LambertDigits.Normality.Divergence.weighted_exists_fractionalMarkov_le
