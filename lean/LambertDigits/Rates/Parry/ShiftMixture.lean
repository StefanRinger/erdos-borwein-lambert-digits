import LambertDigits.Rates.Parry.MeanLaw

/-! # Exact dyadic observation laws and their shifted mixture -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages LambertDigits.Foundations.Entropy
open scoped Classical BigOperators
namespace LambertDigits.Rates.Parry

def observedSampleLaw {Ω α : Type*} [Fintype α] [DecidableEq α] (S : Sample Ω) (X : Ω→α) : Law α where
  mass := S.law X
  nonneg := S.law_nonneg X
  sum_eq_one := S.sum_law_univ X

theorem observedSampleLaw_event {Ω α : Type*} [Fintype α] [DecidableEq α]
    (S : Sample Ω) (X : Ω→α) (A : Finset α) :
    (∑ a∈A,(observedSampleLaw S X).mass a)=S.law (fun n => decide (X n∈A)) true := by
  change (∑ a∈A,S.law X a)=_
  simp only [Sample.law,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [decide_eq_true_eq]
  simp [eq_comm]

/-- Total variation of the genuine mean shifted law is bounded by the
same position error, without a factor for the size of the alphabet. -/
theorem dyadic_shift_mean_tv {α : Type*} [Fintype α] [DecidableEq α] {n ell : ℕ}
    (hn : 0<n) (k : Fin n→ℕ) (hk : ∀ i,k i≤ell)
    {Y : ℝ} (hY : 2≤Y) (X : ℕ→α) :
    finiteTV (meanLaw hn (fun i => observedSampleLaw (dyadicSample Y (by linarith))
      (fun m => X (m+k i)))).mass
      (observedSampleLaw (dyadicSample Y (by linarith)) X).mass ≤ 2*(ell:ℝ)/Y := by
  let S := dyadicSample Y (by linarith : 1≤Y)
  let p := meanLaw hn (fun i => observedSampleLaw S (fun m => X (m+k i)))
  let q := observedSampleLaw S X
  let A := univ.filter (fun a => q.mass a≤p.mass a)
  have hh := dyadic_shift_mean_close hn k hk hY (fun m => decide (X m∈A)) true
  change |((∑ i,S.law (fun m => decide (X (m+k i)∈A)) true)/(n:ℝ))-
    S.law (fun m => decide (X m∈A)) true|≤_ at hh
  have he : (∑ a∈A,p.mass a)-(∑ a∈A,q.mass a)=
      ((∑ i,S.law (fun m => decide (X (m+k i)∈A)) true)/(n:ℝ))-
        S.law (fun m => decide (X m∈A)) true := by
    rw [show (∑ a∈A,p.mass a)=(∑ i,∑ a∈A,
      (observedSampleLaw S (fun m => X (m+k i))).mass a)/(n:ℝ) from meanLaw_event hn _ A]
    simp_rw [observedSampleLaw_event]
    dsimp only [q]
    rw [observedSampleLaw_event]
  change finiteTV p.mass q.mass≤_
  rw [finiteTV_eq_positive_event p.mass q.mass p.sum_eq_one q.sum_eq_one]
  change (∑ a∈A,p.mass a)-(∑ a∈A,q.mass a)≤_
  rw [he]
  exact (le_abs_self _).trans hh

/-- Triangle inequality for finite total variation, keeping all atoms. -/
theorem finiteTV_triangle {α : Type*} [Fintype α] (p q r : α→ℝ) :
    finiteTV p r≤finiteTV p q+finiteTV q r := by
  unfold finiteTV finiteL1
  have hs := sum_le_sum (s:=(univ:Finset α)) (fun a _ => abs_sub_le (p a) (q a) (r a))
  rw [sum_add_distrib] at hs
  linarith

#print axioms dyadic_shift_mean_tv
end LambertDigits.Rates.Parry
