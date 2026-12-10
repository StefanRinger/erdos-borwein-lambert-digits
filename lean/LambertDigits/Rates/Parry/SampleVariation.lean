import LambertDigits.Rates.Parry.ShiftMixture

/-! # Finite observation total variation from literal sample events -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy
open scoped Classical
namespace LambertDigits.Rates.Parry

theorem observedSampleLaw_tv_le {Ω Ξ α : Type*} [Fintype α] [DecidableEq α]
    (S : Sample Ω) (T : Sample Ξ) (X : Ω→α) (Z : Ξ→α) {E : ℝ}
    (hE : ∀ A : Finset α,|S.law (fun n => decide (X n∈A)) true-
      T.law (fun n => decide (Z n∈A)) true|≤E) :
    finiteTV (observedSampleLaw S X).mass (observedSampleLaw T Z).mass≤E := by
  let p:=observedSampleLaw S X
  let q:=observedSampleLaw T Z
  let A:=univ.filter (fun a => q.mass a≤p.mass a)
  have hh:=hE A
  rw [←observedSampleLaw_event S X A,←observedSampleLaw_event T Z A] at hh
  calc
    _ = (∑ a∈A,p.mass a)-(∑ a∈A,q.mass a) :=
      finiteTV_eq_positive_event _ _ p.sum_eq_one q.sum_eq_one
    _ ≤ |(∑ a∈A,p.mass a)-(∑ a∈A,q.mass a)| := le_abs_self _
    _ ≤ _ := hh

/-- The literal near-scale position estimate also holds in total variation,
uniformly over every finite observation alphabet. -/
theorem dyadic_near_scale_tv {α : Type*} [Fintype α] [DecidableEq α] (X : ℕ→α)
    {theta Y V : ℝ} (ht : 0<theta) (htm : theta≤1/6) (hY : 2/theta≤Y)
    (hlo : Y≤V) (hhi : V≤(1+theta)*Y) :
    finiteTV (observedSampleLaw (dyadicSample Y
      (by have hh:=rate_scale_two_le ht (by linarith) hY; linarith)) X).mass
      (observedSampleLaw (dyadicSample V
        (by have hh:=rate_scale_two_le ht (by linarith) hY; linarith)) X).mass≤3*theta := by
  apply observedSampleLaw_tv_le
  intro A
  exact dyadic_law_near_scale (fun n => decide (X n∈A)) ht htm hY hlo hhi true

end LambertDigits.Rates.Parry
