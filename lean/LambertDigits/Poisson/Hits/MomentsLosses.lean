import LambertDigits.Poisson.Hits.MomentsMarks

/-!
# Bounded target weights and missing source incidences

Original source weights are extended by zero when an incidence is
deleted or lands outside the target window. For weights in [0,1],
each missing incidence costs at most one. The initial class average
remains unchanged; in particular, bad classes are not renormalized.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits

/-- The exact difference between the complete weighted source list
and the actual weighted hits. -/
theorem weighted_land_loss_eq {ι α : Type*} [Fintype ι] [Fintype α]
    (landung : ι → Option α) (lam : α → ℝ) (gewicht : ι → ℝ)
    (hlabel : ∀ i a, landung i = some a → lam a = gewicht i) :
    (∑ i, gewicht i) - (∑ a, lam a * (incidenceHits landung a : ℝ)) =
      ∑ i ∈ univ.filter (fun i => landung i = none), gewicht i := by
  rw [incidence_hits_weighted_balance landung lam gewicht hlabel,
    ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro i _
  cases hi : landung i <;> simp

/-- Each missing source-word incidence costs at most one, even when
a site serves several word incidences with different marks. -/
theorem weighted_land_loss_bound {ι α : Type*} [Fintype ι] [Fintype α]
    (landung : ι → Option α) (lam : α → ℝ) (gewicht : ι → ℝ)
    (hlabel : ∀ i a, landung i = some a → lam a = gewicht i)
    (hw0 : ∀ i, 0 ≤ gewicht i) (hw1 : ∀ i, gewicht i ≤ 1) :
    0 ≤ (∑ i, gewicht i) - (∑ a, lam a * (incidenceHits landung a : ℝ)) ∧
    (∑ i, gewicht i) - (∑ a, lam a * (incidenceHits landung a : ℝ)) ≤
      ((univ.filter fun i => landung i = none).card : ℝ) := by
  rw [weighted_land_loss_eq landung lam gewicht hlabel]
  constructor
  · exact sum_nonneg (fun i _ => hw0 i)
  · calc
      _ ≤ ∑ _i ∈ univ.filter (fun i => landung i = none), (1 : ℝ) :=
        sum_le_sum (fun i _ => hw1 i)
      _ = _ := by simp

/-- The absolute loss is bounded by the same unweighted deletion count;
no sum of absolute target intensities appears. -/
theorem abs_weighted_land_loss_le {ι α : Type*} [Fintype ι] [Fintype α]
    (landung : ι → Option α) (lam : α → ℝ) (gewicht : ι → ℝ)
    (hlabel : ∀ i a, landung i = some a → lam a = gewicht i)
    (hw0 : ∀ i, 0 ≤ gewicht i) (hw1 : ∀ i, gewicht i ≤ 1) :
    |(∑ i, gewicht i) - (∑ a, lam a * (incidenceHits landung a : ℝ))| ≤
      ((univ.filter fun i => landung i = none).card : ℝ) := by
  obtain ⟨h0, h1⟩ := weighted_land_loss_bound landung lam gewicht hlabel hw0 hw1
  rwa [abs_of_nonneg h0]

/-- Integrating the loss with arbitrary original nonnegative weights.
Even unusable initial classes retain their full weight. -/
theorem abs_weighted_land_mean_loss_le {Ω ι α : Type*}
    [Fintype Ω] [Fintype ι] [Fintype α]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (landung : Ω → ι → Option α) (lam : Ω → α → ℝ) (gewicht : Ω → ι → ℝ)
    (hlabel : ∀ ω i a, landung ω i = some a → lam ω a = gewicht ω i)
    (hw0 : ∀ ω i, 0 ≤ gewicht ω i) (hw1 : ∀ ω i, gewicht ω i ≤ 1) :
    |(∑ ω, p ω * ∑ i, gewicht ω i) -
      (∑ ω, p ω * ∑ a, lam ω a * (incidenceHits (landung ω) a : ℝ))| ≤
      ∑ ω, p ω * ((univ.filter fun i => landung ω i = none).card : ℝ) := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ ω, |p ω * ((∑ i, gewicht ω i) -
        (∑ a, lam ω a * (incidenceHits (landung ω) a : ℝ)))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro ω _
      rw [abs_mul, abs_of_nonneg (hp ω)]
      exact mul_le_mul_of_nonneg_left
        (abs_weighted_land_loss_le (landung ω) (lam ω) (gewicht ω)
          (hlabel ω) (hw0 ω) (hw1 ω)) (hp ω)

#print axioms weighted_land_loss_bound
#print axioms abs_weighted_land_mean_loss_le

end LambertDigits.Poisson.Hits
