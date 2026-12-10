import LambertDigits.Additive.Model.TameModelLaws
import LambertDigits.Additive.Model.TameInitialClasses
import LambertDigits.Arithmetic.Model.Recovery

/-! # Actual source lists for the general plus model

The finite list and mass theory is reused from LambertDigits.Arithmetic.Model. Only the actual
height n+f(n), the C-boundary, and comparison under nonsaturation and
exclusion of large prime squares are new. No void theorem is used as input.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def emptyIndicator (f : ℕ → ℕ) (m : ℕ) : ℝ := if H f m = 0 then 1 else 0

theorem empty_indicator_nonneg (f : ℕ → ℕ) (m : ℕ) : 0 ≤ emptyIndicator f m := by
  unfold emptyIndicator
  split_ifs <;> norm_num

theorem empty_indicator_le_one (f : ℕ → ℕ) (m : ℕ) : emptyIndicator f m ≤ 1 := by
  unfold emptyIndicator
  split_ifs <;> norm_num

def innerEmpty (f : ℕ → ℕ) (m L x : ℕ) : Prop :=
  ∀ j ∈ Icc 1 L, shift f (m + j) ≠ m + x

theorem h_zero_inner_empty (f : ℕ → ℕ) (m L x : ℕ) (h : H f (m + x) = 0) :
    innerEmpty f m L x := by
  intro j hj
  exact (H_eq_zero_iff f (m + x)).mp h (m + j) (by have := (mem_Icc.mp hj).1; omega)

theorem inner_empty_or_outside (f : ℕ → ℕ) (m L x : ℕ) (hi : innerEmpty f m L x) :
    H f (m + x) = 0 ∨ ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧
      shift f q = m + x := by
  by_cases hh : H f (m + x) = 0
  · exact Or.inl hh
  · right
    obtain ⟨q, hq, hland⟩ := (H_ne_zero_iff f (m + x)).mp hh
    refine ⟨q, hq, ?_, hland⟩
    intro hinner
    have hj : q - m ∈ Icc 1 L := by
      have := mem_Ioc.mp hinner
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact hi (q - m) hj (by simpa only [Nat.add_sub_of_le (mem_Ioc.mp hinner).1.le] using hland)

theorem inner_empty_indicator_le (f : ℕ → ℕ) (m L x : ℕ) :
    (if innerEmpty f m L x then (1 : ℝ) else 0) ≤
      emptyIndicator f (m + x) +
        if (∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ shift f q = m + x)
        then 1 else 0 := by
  by_cases hi : innerEmpty f m L x
  · rw [if_pos hi]
    rcases inner_empty_or_outside f m L x hi with hh | ha
    · simp only [emptyIndicator, if_pos hh]
      split_ifs <;> norm_num
    · rw [if_pos ha]
      linarith [empty_indicator_nonneg f (m + x)]
  · rw [if_neg hi]
    split_ifs <;> linarith [empty_indicator_nonneg f (m + x)]

def rawPlusList (f : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : Finset (ℕ × ℕ) :=
  if retained t then
    ((shiftIncidences ds L s t).image
      (fun dj => (dj.1, dj.2 + f (coverIndex dj.1 n + dj.2)))).filter
        (fun dx => dx ∈ cells ds x₀ ell)
  else ∅

def plusList (f : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawPlusList f ds x₀ ell L s n retained t)

theorem raw_plus_list_subset (f : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    rawPlusList f ds x₀ ell L s n retained t ⊆ cells ds x₀ ell := by
  intro a ha
  unfold rawPlusList at ha
  split_ifs at ha
  · exact (mem_filter.mp ha).2
  · simp at ha

theorem plus_list_eq_ite (f : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    plusList f ds x₀ ell L s n retained t =
      if retained t then plusList f ds x₀ ell L s n (fun _ => True) t else ∅ := by
  by_cases ht : retained t
  · simp only [plusList, rawPlusList, if_pos ht, if_true]
  · simp only [plusList, rawPlusList, if_neg ht, encode_list_empty]

theorem card_plus_list_le (f : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    (plusList f ds x₀ ell L s n retained t).card ≤
      (shiftIncidences ds L s t).card := by
  rw [plusList, card_encode_list (raw_plus_list_subset _ _ _ _ _ _ _ _ _)]
  unfold rawPlusList
  split_ifs
  · exact (card_filter_le _ _).trans card_image_le
  · simp

theorem empty_loss_plus_deletion (f : ℕ → ℕ) (ds : Finset ℕ) (x₀ ell L s n k : ℕ)
    (retained : ℕ → Prop) :
    (emptyCells (fun i : Fin k => plusList f ds x₀ ell L s n retained i.val)).card ≤
      (emptyCells (fun i : Fin k => plusList f ds x₀ ell L s n (fun _ => True) i.val)).card +
      ∑ i : Fin k, if retained i.val then 0 else (shiftIncidences ds L s i.val).card := by
  apply (empty_loss_le_lists_differences _ _).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  rw [plus_list_eq_ite f ds x₀ ell L s n retained i.val]
  by_cases hi : retained i.val
  · simp [hi]
  · simp only [hi, if_false, sdiff_empty]
    exact card_plus_list_le _ _ _ _ _ _ _ _ _

theorem mem_raw_plus_list_iff {f : ℕ → ℕ} {ds : Finset ℕ} {x₀ ell L s n t d x : ℕ}
    {retained : ℕ → Prop} :
    (d, x) ∈ rawPlusList f ds x₀ ell L s n retained t ↔
      retained t ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = t ∧
          shift f (coverIndex d n + j) = coverIndex d n + x := by
  by_cases hb : retained t
  · simp only [rawPlusList, if_pos hb, mem_filter, mem_image,
      shiftIncidences, incidences, cells, mem_product, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨d', j⟩, ⟨⟨hd, hj⟩, ht⟩, heq⟩, hcell⟩
      have hd' : d' = d := congrArg Prod.fst heq
      subst d'
      refine ⟨hb, hcell.1, hcell.2.1, hcell.2.2, j, hj.1, hj.2, ht, ?_⟩
      have hx := congrArg Prod.snd heq
      dsimp only at hx
      unfold shift
      omega
    · rintro ⟨_, hd, hx₀, hxell, j, hj₁, hjL, ht, hx⟩
      refine ⟨⟨(d, j), ⟨⟨hd, hj₁, hjL⟩, ht⟩, ?_⟩, hd, hx₀, hxell⟩
      apply Prod.ext
      · rfl
      · unfold shift at hx
        dsimp only
        omega
  · simp [rawPlusList, hb]

def arithList (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) : Finset (Fin (TameParameters.J C Y η)) :=
  plusList f (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.val n (retained Y gut s) i.val

def fullArithList (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (i : Fin (k C Y)) : Finset (Fin (TameParameters.J C Y η)) :=
  plusList f (words Y η) (TameParameters.x0 C Y) (ell Y)
    (TameParameters.LPrime C Y) s.val n (fun _ => True) i.val

theorem full_arith_list_empty_iff (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (n : ℕ) (a : Fin (TameParameters.J C Y η)) :
    a ∈ emptyCells (fullArithList f C Y η s n) ↔
      innerEmpty f
        (coverIndex ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val.1 n)
        (TameParameters.LPrime C Y)
        ((cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a).val.2 := by
  let c := (cellsEncoding (words Y η) (TameParameters.x0 C Y) (ell Y)).symm a
  have hc := mem_product.mp c.property
  have hd : c.val.1 ∈ words Y η := hc.1
  have hx : c.val.2 ∈ Ioc (TameParameters.x0 C Y) (ell Y) := hc.2
  rw [mem_empty_cells]
  change (∀ i : Fin (k C Y), a ∉ fullArithList f C Y η s n i) ↔
    innerEmpty f (coverIndex c.val.1 n) (TameParameters.LPrime C Y) c.val.2
  constructor
  · intro h j hj hland
    let t := sourceShift c.val.1 s.val j
    have ht : t < k C Y := (source_shift_lt (dilations_pos hd)
      (dilations_le hd) (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
    let i : Fin (k C Y) := ⟨t, ht⟩
    apply h i
    apply (mem_encode_list_iff _ a).mpr
    exact mem_raw_plus_list_iff.mpr ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
      j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, rfl, hland⟩
  · intro h i hai
    have hcraw := (mem_encode_list_iff _ a).mp hai
    rcases mem_raw_plus_list_iff.mp hcraw with ⟨_, _, _, _, j, hj1, hjL, _, hland⟩
    exact h j (mem_Icc.mpr ⟨hj1, hjL⟩) hland

/-- On retained classes, the new source identity gives the actual f-value. -/
theorem arith_list_eq_list {f : ℕ → ℕ} (hf : Class f) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ TameParameters.candidates C Y, ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ t ∈ TameParameters.candidates C Y, ∀ p : ℕ,
      p.Prime → P Y < p → ¬p ^ 2 ∣ n + t)
    (i : Fin (k C Y)) :
    arithList f C Y η (goodClass C Y) s n i =
      list f C Y η (goodClass C Y) s i
        (meanCount Y n i.val + remainderCount Y n i.val) := by
  unfold arithList list plusList targetList
  congr 1
  unfold rawPlusList rawTargetList
  by_cases hi : retained Y (goodClass C Y) s i.val
  · simp only [if_pos hi]
    congr 1
    apply image_congr
    intro dj hdj
    rcases mem_filter.mp hdj with ⟨hdj, hdt⟩
    rcases mem_product.mp hdj with ⟨hd, hj⟩
    have ht : i.val ∈ TameParameters.candidates C Y := mem_range.mpr i.isLt
    have hw := function_of_source_on_good_class hf C Y s n dj.1 dj.2 i.val
      hi.1 ht hn (dilations_pos hd) (mem_Icc.mp hj).1 hdt
      (hdQ _ hd) (hdP _ hd) (hcover _ hd) hPU (hrest _ ht) (hsquare _ ht)
    apply Prod.ext
    · rfl
    · dsimp only
      rw [hw]
      unfold kappa
      omega
  · simp only [if_neg hi]

theorem model_list_eq_arith_list {f : ℕ → ℕ} (hf : Class f) (C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (nz : ℕ × (TameParameters.Offset C Y → ℕ)) (hnz : K.law.mass nz ≠ 0)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ TameParameters.candidates C Y, ((nz.1 + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ t ∈ TameParameters.candidates C Y, ∀ p : ℕ,
      p.Prime → P Y < p → ¬p ^ 2 ∣ nz.1 + t)
    (hmodell : ∀ t : TameParameters.Offset C Y, meanCount Y nz.1 t.val = nz.2 t)
    (i : Fin (k C Y)) :
    list f C Y η (goodClass C Y) s i
      (poissonPathEquiv C Y nz.2 i + remainderPath C Y η (goodClass C Y) s nz.1 i) =
      arithList f C Y η (goodClass C Y) s nz.1 i := by
  have hn : nz.1 % Q Y = s.val :=
    (mem_filter.mp (model_coupling_on_class C Y s K nz hnz)).2
  rw [list_masked_remainder]
  have hzi : poissonPathEquiv C Y nz.2 i = meanCount Y nz.1 i.val :=
    (hmodell (offsetEquiv C Y i)).symm
  rw [hzi]
  exact (arith_list_eq_list hf C Y η s nz.1 hn hdQ hdP hcover hPU hrest hsquare i).symm

def modelListsPath (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (TameParameters.Offset C Y → ℕ))
    (i : Fin (k C Y)) : Finset (Fin (TameParameters.J C Y η)) :=
  list f C Y η gut s i (poissonPathEquiv C Y nz.2 i + remainderPath C Y η gut s nz.1 i)

theorem model_field_p_image (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) (s : Fin (Q Y))
    (x : Fin (k C Y) → Finset (Fin (TameParameters.J C Y η))) :
    (modelField f C Y η gut K).P s x =
      ((K s).law.image (modelListsPath f C Y η gut s)).mass x := by
  change ((((K s).law.image (fun nz =>
    (poissonPathEquiv C Y nz.2, remainderPath C Y η gut s nz.1))).image
      (fun zw i => zw.1 i + zw.2 i)).image (fun y i => list f C Y η gut s i (y i))).mass x = _
  rw [DiscreteDistribution.image_composition_mass,
    DiscreteDistribution.image_composition_mass]
  rfl

theorem model_field_empty_eq (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    (modelField f C Y η gut K).empty =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => emptyProportion (modelListsPath f C Y η gut s nz)) := by
  rw [ReadField.empty_eq_weighted]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * _ = _
  congr 1
  simp_rw [model_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

theorem empty_loss_arith_deletion (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) :
    (emptyCells (arithList f C Y η gut s n)).card ≤
      (emptyCells (fullArithList f C Y η s n)).card +
      ∑ i : Fin (k C Y), if retained Y gut s i.val then 0
        else (shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val).card :=
  empty_loss_plus_deletion _ _ _ _ _ _ _ _ _

#print axioms full_arith_list_empty_iff
#print axioms arith_list_eq_list
#print axioms model_list_eq_arith_list
#print axioms model_field_empty_eq

end LambertDigits.Additive.Model.TameModel
