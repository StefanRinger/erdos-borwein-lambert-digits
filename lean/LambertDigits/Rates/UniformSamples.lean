import LambertDigits.Foundations.Canonical.Foundations_Entropy.SamplesEntropyContinuity

/-!
# Sharp comparison of actual uniform samples

These finite inequalities supply the boundary constants.
They apply to every observation of the original samples.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Rates

/-- The ordinary uniform average on a finite set. -/
def uniformAverage {ι : Type*} (s : Finset ι) (F : ι → ℝ) : ℝ :=
  (∑ i ∈ s, F i) / s.card

private theorem uniformAverage_sub_le_of_card_le {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty)
    (hcard : t.card ≤ s.card) (F : ι → ℝ)
    (hF0 : ∀ i, 0 ≤ F i) (hF1 : ∀ i, F i ≤ 1) :
    uniformAverage s F - uniformAverage t F ≤ ((s \ t).card : ℝ) / s.card := by
  have ha : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hb : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hba : (t.card : ℝ) ≤ s.card := by exact_mod_cast hcard
  have hcommon : (∑ i ∈ s ∩ t, F i) / (s.card : ℝ) ≤
      (∑ i ∈ t, F i) / (t.card : ℝ) := by
    calc
      _ ≤ (∑ i ∈ s ∩ t, F i) / (t.card : ℝ) :=
        div_le_div_of_nonneg_left (sum_nonneg fun i _ => hF0 i) hb hba
      _ ≤ _ := div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => hF0 i)) hb.le
  have hrest : (∑ i ∈ s \ t, F i) ≤ ((s \ t).card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s \ t, (1 : ℝ) := sum_le_sum fun i _ => hF1 i
      _ = _ := by simp
  unfold uniformAverage
  rw [← sum_inter_add_sum_sdiff s t F, add_div]
  exact (by linarith : _ ≤ (∑ i ∈ s \ t, F i) / (s.card : ℝ)).trans
    (div_le_div_of_nonneg_right hrest ha.le)

/-- Optimal common-point bound when the first sample is the larger one. -/
theorem uniformAverage_abs_sub_le_of_card_le {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty)
    (hcard : t.card ≤ s.card) (F : ι → ℝ)
    (hF0 : ∀ i, 0 ≤ F i) (hF1 : ∀ i, F i ≤ 1) :
    |uniformAverage s F - uniformAverage t F| ≤ ((s \ t).card : ℝ) / s.card := by
  have hpos := uniformAverage_sub_le_of_card_le s t hs ht hcard F hF0 hF1
  have hneg := uniformAverage_sub_le_of_card_le s t hs ht hcard (fun i => 1 - F i)
    (fun i => sub_nonneg.mpr (hF1 i)) (fun i => by linarith [hF0 i])
  have hcompl (u : Finset ι) (hu : u.Nonempty) :
      uniformAverage u (fun i => 1 - F i) = 1 - uniformAverage u F := by
    unfold uniformAverage
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_div]
    rw [div_self (by exact_mod_cast hu.card_pos.ne')]
  rw [hcompl s hs, hcompl t ht] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Uniform laws are close whenever both lost boundary strips are small. -/
theorem uniformAverage_abs_sub_le {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty)
    (F : ι → ℝ) (hF0 : ∀ i, 0 ≤ F i) (hF1 : ∀ i, F i ≤ 1)
    {E L : ℝ} (hL : 0 < L) (hsL : L ≤ s.card) (htL : L ≤ t.card)
    (hst : ((s \ t).card : ℝ) ≤ E) (hts : ((t \ s).card : ℝ) ≤ E) :
    |uniformAverage s F - uniformAverage t F| ≤ E / L := by
  have hE : 0 ≤ E := (Nat.cast_nonneg _).trans hst
  rcases le_total t.card s.card with hc | hc
  · exact (uniformAverage_abs_sub_le_of_card_le s t hs ht hc F hF0 hF1).trans
      ((div_le_div_of_nonneg_right hst (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left hE hL hsL))
  · rw [abs_sub_comm]
    exact (uniformAverage_abs_sub_le_of_card_le t s ht hs hc F hF0 hF1).trans
      ((div_le_div_of_nonneg_right hts (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left hE hL htL))

/-- The sharp finite-set estimate for every event of every observation. -/
theorem uniformSample_law_abs_sub_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s t : Finset ι) (hs : s.Nonempty) (ht : t.Nonempty) (X : ι → α) (a : α)
    {E L : ℝ} (hL : 0 < L) (hsL : L ≤ s.card) (htL : L ≤ t.card)
    (hst : ((s \ t).card : ℝ) ≤ E) (hts : ((t \ s).card : ℝ) ≤ E) :
    |(LambertDigits.Averages.Sample.uniformOn s hs).law X a -
      (LambertDigits.Averages.Sample.uniformOn t ht).law X a| ≤ E / L := by
  rw [LambertDigits.Averages.Sample.uniformOn_law_eq_sum,
    LambertDigits.Averages.Sample.uniformOn_law_eq_sum]
  exact uniformAverage_abs_sub_le s t hs ht (fun i => if X i = a then 1 else 0)
    (by intro i; split_ifs <;> norm_num) (by intro i; split_ifs <;> norm_num)
    hL hsL htL hst hts

#print axioms uniformSample_law_abs_sub_le

end LambertDigits.Rates
