import LambertDigits.Poisson.Hits.MarksStatistics
import LambertDigits.Poisson.Hits.MarksSources
import LambertDigits.Poisson.Hits.MomentsLosses
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-!
# The exact landing loss weighted by the target

Every marked cell of a list has a unique source incidence (d,j).
Its weight is already fixed by this source. Since weights lie in
[0,1], the weighted loss is at most the unweighted loss.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits
set_option backward.isDefEq.respectTransparency false

/-- A weight preserving injection loses at most its missing cardinality
when all source weights lie in [0,1]. -/
theorem weighted_injection_loss {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → β) (hf : Set.InjOn f s) (ht : ∀ a ∈ s, f a ∈ t)
    (w : β → ℝ) (hw0 : ∀ b ∈ t, 0 ≤ w b) (hw1 : ∀ b ∈ t, w b ≤ 1) :
    0 ≤ (∑ b ∈ t, w b) - (∑ a ∈ s, w (f a)) ∧
      (∑ b ∈ t, w b) - (∑ a ∈ s, w (f a)) ≤ (t.card : ℝ) - s.card := by
  have hsub : s.image f ⊆ t := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact ht a ha
  have heq := sum_sdiff_eq_sub (f := w) hsub
  rw [sum_image hf] at heq
  rw [← heq]
  constructor
  · exact sum_nonneg (fun b hb => hw0 b (mem_sdiff.mp hb).1)
  · have hsum : (∑ b ∈ t \ s.image f, w b) ≤ ((t \ s.image f).card : ℝ) := by
      calc
        _ ≤ ∑ _b ∈ t \ s.image f, (1 : ℝ) :=
          sum_le_sum (fun b hb => hw1 b (mem_sdiff.mp hb).1)
        _ = _ := by simp
    have hcard := card_sdiff_add_card_eq_card hsub
    rw [card_image_of_injOn hf] at hcard
    have hcardR : ((t \ s.image f).card : ℝ) + s.card = t.card := by exact_mod_cast hcard
    linarith

/-- Weighted decomposition of sources by their actual offset. -/
theorem sum_fin_source_fibers_weighted (A : Finset (ℕ × ℕ)) (s k : ℕ)
    (hA : ∀ dj ∈ A, LambertDigits.Arithmetic.Model.sourceShift dj.1 s dj.2 < k) (w : ℕ × ℕ → ℝ) :
    (∑ i : Fin k, ∑ dj ∈ A.filter
      (fun dj => LambertDigits.Arithmetic.Model.sourceShift dj.1 s dj.2 = i.val), w dj) = ∑ dj ∈ A, w dj := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro dj hdj
  let q : Fin k := ⟨LambertDigits.Arithmetic.Model.sourceShift dj.1 s dj.2, hA dj hdj⟩
  change (∑ i : Fin k, if q.val = i.val then w dj else 0) = w dj
  simp only [← Fin.ext_iff, sum_ite_eq, mem_univ, if_true]

namespace TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The weight of an individual word-source, determined before reading. -/
def sourcesWeight (π : LambertDigits.Digits.Laws.MarkDensity) (Y : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (dj : ℕ × ℕ) : ℝ :=
  π R (label Y R hR s dj.1 (sourceShift dj.1 s.val dj.2))

def sourcesWeightSum (π : LambertDigits.Digits.Laws.MarkDensity) (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) : ℝ :=
  ∑ dj ∈ incidences (words Y η) (LPrime Y), sourcesWeight π Y R hR s dj

/-- Reconstructing the source from an actual hypothetical landing. -/
def sourcePreimage (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y)) (R y : ℕ)
    (a : Fin (J Y η * G R)) : ℕ × ℕ :=
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm (marksCellProjection a)
  (c.val.1, c.val.2 + y + kappa Y s c.val.1 i.val)

theorem source_preimage_mem (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ)
    (a : Fin (J Y η * G R)) (ha : a ∈ list Y η R hR gut s i y) :
    sourcePreimage Y η s i R y a ∈
      shiftIncidences (words Y η) (LPrime Y) s.val i.val := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm b
  have hraw : c.val ∈ rawMinusTargetList (words Y η) (x0 Y) (ell Y)
      (LPrime Y) s.val (kappa Y s) (retained Y gut s) i.val y :=
    (mem_encode_list_iff _ b).mp hb
  obtain ⟨_, hd, _, _, j, hj1, hjL, ht, hland⟩ := mem_raw_minus_target_list_iff.mp hraw
  simp only [sourcePreimage, marks_projection_lift]
  change (c.val.1, c.val.2 + y + kappa Y s c.val.1 i.val) ∈
    shiftIncidences (words Y η) (LPrime Y) s.val i.val
  rw [hland]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_Icc.mpr ⟨hj1, hjL⟩⟩, ht⟩

theorem source_preimage_inj_on (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    Set.InjOn (sourcePreimage Y η s i R y) (list Y η R hR gut s i y) := by
  intro a ha b hb hab
  have hd := congrArg Prod.fst hab
  have hj := congrArg Prod.snd hab
  dsimp only [sourcePreimage] at hd hj
  have hx :
      ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm (marksCellProjection a)).val.2 =
      ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm (marksCellProjection b)).val.2 := by
    rw [hd] at hj
    omega
  have hp : marksCellProjection a = marksCellProjection b := by
    apply (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm.injective
    exact Subtype.ext (Prod.ext hd hx)
  exact list_proj_inj_on Y η R hR gut s i y ha hb hp

theorem target_source_preimage (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (π : LambertDigits.Digits.Laws.MarkDensity) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ)
    (a : Fin (J Y η * G R)) (ha : a ∈ list Y η R hR gut s i y) :
    target π R a = sourcesWeight π Y R hR s (sourcePreimage Y η s i R y a) := by
  have ht := (mem_filter.mp (source_preimage_mem Y η R hR gut s i y a ha)).2
  unfold sourcesWeight
  rw [ht]
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  simpa only [sourcePreimage, marks_projection_lift] using
    target_of_landing Y η R hR π s i b

/-- Every individual list has exactly the correct source weight loss. -/
theorem list_weighted_loss (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y)) (y : ℕ) :
    0 ≤ (∑ dj ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val,
      sourcesWeight π Y R hR s dj) - ∑ a ∈ list Y η R hR gut s i y, target π R a ∧
    (∑ dj ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val,
      sourcesWeight π Y R hR s dj) - (∑ a ∈ list Y η R hR gut s i y, target π R a) ≤
      ((shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℝ) -
        (list Y η R hR gut s i y).card := by
  have hh := weighted_injection_loss (list Y η R hR gut s i y)
    (shiftIncidences (words Y η) (LPrime Y) s.val i.val)
    (sourcePreimage Y η s i R y) (source_preimage_inj_on Y η R hR gut s i y)
    (source_preimage_mem Y η R hR gut s i y)
    (sourcesWeight π Y R hR s)
    (fun dj _ => hπ.nonneg R hR _)
    (fun dj _ => by
      unfold sourcesWeight
      rw [← hπ.sum_eq_one R hR]
      exact single_le_sum (fun γ _ => hπ.nonneg R hR γ) (mem_univ _))
  have heq : (∑ a ∈ list Y η R hR gut s i y,
      sourcesWeight π Y R hR s (sourcePreimage Y η s i R y a)) =
      ∑ a ∈ list Y η R hR gut s i y, target π R a :=
    sum_congr rfl (fun a ha => (target_source_preimage Y η R hR π gut s i y a ha).symm)
  rwa [heq] at hh

/-- All sources lie in the prescribed offset alphabet. -/
theorem incidences_shift_lt (Y η : ℝ) (s : Fin (Q Y))
    (dj : ℕ × ℕ) (hdj : dj ∈ incidences (words Y η) (LPrime Y)) :
    sourceShift dj.1 s.val dj.2 < k Y := by
  obtain ⟨hd, hj⟩ := mem_product.mp hdj
  exact (source_shift_lt (dilations_pos hd) (dilations_le hd)
    (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)

/-- The actual marked hits lose at most the number of missing source
incidences, pointwise before any averaging. -/
theorem path_weighted_loss (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    {π : LambertDigits.Digits.Laws.MarkDensity} (hπ : LambertDigits.Digits.Laws.marksDensities π)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    0 ≤ sourcesWeightSum π Y η R hR s -
      weightStatistics π (fun i => list Y η R hR gut s i (y i)) ∧
    sourcesWeightSum π Y η R hR s -
      weightStatistics π (fun i => list Y η R hR gut s i (y i)) ≤
      (I Y η : ℝ) - hitsSum (fun i => list Y η R hR gut s i (y i)) := by
  have hweight := sum_fin_source_fibers_weighted
    (incidences (words Y η) (LPrime Y)) s.val (k Y)
    (incidences_shift_lt Y η s) (sourcesWeight π Y R hR s)
  have hcard : (∑ i : Fin (k Y),
      ((shiftIncidences (words Y η) (LPrime Y) s.val i.val).card : ℝ)) = I Y η := by
    have hn := sum_fin_source_fibers (incidences (words Y η) (LPrime Y)) s.val (k Y)
      (incidences_shift_lt Y η s)
    rw [card_incidences] at hn
    exact_mod_cast hn
  have h0 := sum_nonneg (s := (univ : Finset (Fin (k Y))))
    (fun i _ => (list_weighted_loss Y η R hR hπ gut s i (y i)).1)
  have h1 := sum_le_sum (s := (univ : Finset (Fin (k Y))))
    (fun i _ => (list_weighted_loss Y η R hR hπ gut s i (y i)).2)
  simp only [sum_sub_distrib] at h0 h1
  change (∑ i : Fin (k Y), ∑ dj ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val,
      sourcesWeight π Y R hR s dj) = sourcesWeightSum π Y η R hR s at hweight
  rw [hweight] at h0 h1
  rw [hcard] at h1
  exact ⟨h0, by simpa only [weightStatistics, hitsSum, Nat.cast_sum] using h1⟩

/-- On every actual source incidence, the residue class label and the
periodically averaged natural mark agree exactly. -/
theorem sources_weight_eq_source_target_weight (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (dj : ℕ × ℕ) (hdj : dj ∈ incidences (words Y η) (LPrime Y)) :
    sourcesWeight LambertDigits.Digits.Laws.elementaryMarkDensity Y R hR s dj =
      sourceTargetWeight R (initialSourceMark Y dj.1 dj.2 s) := by
  have hd := (mem_product.mp hdj).1
  have hdA : dj.1 ∣ smallPartial Y s (sourceShift dj.1 s.val dj.2) :=
    dvd_small_partial Y s dj.1 _ (hdQ _ hd) (dvd_add_source_shift (dilations_pos hd))
  have hA := small_partial_pos Y s (sourceShift dj.1 s.val dj.2)
  have hquot : smallPartial Y s (sourceShift dj.1 s.val dj.2) / dj.1 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hA hdA) (dilations_pos hd)).ne'
  unfold sourcesWeight
  symm
  apply sourceTargetWeight_eq
  unfold initialSourceMark label
  exact (markResidue_val R hR hquot).symm

/-- The source weight average with all original initial classes. -/
theorem sources_weight_sum_mean (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) :
    (∑ s, initialWeight Y s *
      sourcesWeightSum LambertDigits.Digits.Laws.elementaryMarkDensity Y η R hR s) =
      fullSourceWeight Y η R := by
  unfold sourcesWeightSum fullSourceWeight initialSourceWeightMean
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro dj hdj
  apply sum_congr rfl
  intro s _
  rw [sources_weight_eq_source_target_weight Y η R hR s hdQ dj hdj]

#print axioms list_weighted_loss
#print axioms path_weighted_loss
#print axioms sources_weight_sum_mean

end TauArray
end LambertDigits.Poisson.Hits
