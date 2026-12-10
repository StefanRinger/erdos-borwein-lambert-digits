import LambertDigits.Arithmetic.Model.ModelConnection
import LambertDigits.Arithmetic.Model.PrimeDecomposition
import LambertDigits.Arithmetic.Model.PositionsTransfer
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Restoring incidences and arithmetic landings

Paper: Proposition, “Merged cells and the unconditional void bound”.
The costs are expressed as finite explicit inequalities. An additional
incidence has at most one target cell; after cell normalization, a global
bad event costs at most its probability.
-/

noncomputable section
open scoped BigOperators Classical
open Finset

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

/-- Exactly the cells with no hit along the given list path. -/
def emptyCells {J k : ℕ} (x : Fin k → Finset (Fin J)) : Finset (Fin J) :=
  univ.filter (fun a => ReadField.hits x a = 0)

theorem mem_empty_cells {J k : ℕ} (x : Fin k → Finset (Fin J)) (a : Fin J) :
    a ∈ emptyCells x ↔ ∀ i, a ∉ x i := by
  simp [emptyCells, ReadField.hits, card_eq_zero, filter_eq_empty_iff]

/-- Normalization over all cells, including discarded initial classes. -/
def emptyProportion {J k : ℕ} (x : Fin k → Finset (Fin J)) : ℝ :=
  (emptyCells x).card / (J : ℝ)

theorem empty_proportion_nonneg {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    0 ≤ emptyProportion x := by unfold emptyProportion; positivity

theorem empty_proportion_le_one {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    emptyProportion x ≤ 1 := by
  by_cases hJ : J = 0
  · simp [emptyProportion, hJ]
  · have hJr : 0 < (J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ
    apply (div_le_one hJr).mpr
    have hc : (emptyCells x).card ≤ J := by
      simpa only [emptyCells, card_univ, Fintype.card_fin] using
        (card_filter_le univ (fun a => ReadField.hits x a = 0))
    exact_mod_cast hc

theorem empty_proportion_eq_sum {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    emptyProportion x = (∑ a : Fin J, if ReadField.hits x a = 0 then 1 else 0) / (J : ℝ) := by
  simp only [emptyProportion, emptyCells, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem ReadField.empty_eq_weighted {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) :
    F.empty = ∑ s, F.π s * ∑ x, F.P s x * emptyProportion x := by
  calc
    F.empty = (∑ s, F.π s * ∑ x, F.P s x *
        ∑ a : Fin J, if ReadField.hits x a = 0 then 1 else 0) / (J : ℝ) := by
      unfold ReadField.empty ReadField.expectation
      congr 1
      apply sum_congr rfl
      intro s _
      congr 1
      rw [sum_comm]
      simp only [mul_sum]
    _ = ∑ s, F.π s * ∑ x, F.P s x * emptyProportion x := by
      simp_rw [empty_proportion_eq_sum, ← mul_div_assoc, ← sum_div]
      simp_rw [← mul_div_assoc, ← sum_div]

/-- A change can occur only at newly added target cells. -/
theorem empty_loss_le_lists_differences {J k : ℕ}
    (x y : Fin k → Finset (Fin J)) :
    (emptyCells x).card ≤ (emptyCells y).card + ∑ i, (y i \ x i).card := by
  have hsub : emptyCells x ⊆ emptyCells y ∪ univ.biUnion (fun i => y i \ x i) := by
    intro a ha
    by_cases hay : a ∈ emptyCells y
    · exact mem_union_left _ hay
    · have hnx : ∀ i, a ∉ x i := (mem_empty_cells x a).mp ha
      have hny : ¬∀ i, a ∉ y i := fun h => hay ((mem_empty_cells y a).mpr h)
      push Not at hny
      obtain ⟨i, hi⟩ := hny
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨hi, hnx i⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- Finite restoration of arbitrary individual incidences. -/
theorem empty_loss_le_incidences {A R : Type} [DecidableEq A]
    (T alt : Finset A) (rest : Finset R) (target : R → Finset A)
    (hziel : ∀ r ∈ rest, (target r).card ≤ 1) :
    (T \ alt).card ≤ (T \ (alt ∪ rest.biUnion target)).card + rest.card := by
  have hsub : T \ alt ⊆ (T \ (alt ∪ rest.biUnion target)) ∪ rest.biUnion target := by
    intro a ha
    by_cases hr : a ∈ rest.biUnion target
    · exact mem_union_right _ hr
    · exact mem_union_left _ (mem_sdiff.mpr
        ⟨(mem_sdiff.mp ha).1, by simpa only [mem_union, not_or] using ⟨(mem_sdiff.mp ha).2, hr⟩⟩)
  have hrest : (rest.biUnion target).card ≤ rest.card :=
    card_biUnion_le.trans ((sum_le_sum hziel).trans_eq (by simp))
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hrest _))

theorem empty_loss_normalized {A R : Type} [DecidableEq A]
    (T alt : Finset A) (rest : Finset R) (target : R → Finset A)
    (hziel : ∀ r ∈ rest, (target r).card ≤ 1) :
    ((T \ alt).card : ℝ) / T.card ≤
      ((T \ (alt ∪ rest.biUnion target)).card : ℝ) / T.card + rest.card / (T.card : ℝ) := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast empty_loss_le_incidences T alt rest target hziel

/-- The normalized void quantity differs by at most one on a global
error event, independently of the number of cells. -/
theorem empty_proportion_global_error {J k : ℕ} (x y : Fin k → Finset (Fin J))
    (schlecht : Prop) (hgleich : ¬schlecht → x = y) :
    |emptyProportion x - emptyProportion y| ≤ if schlecht then 1 else 0 := by
  by_cases h : schlecht
  · simp only [h, if_true]
    exact abs_le.mpr ⟨by linarith [empty_proportion_nonneg x, empty_proportion_le_one y],
      by linarith [empty_proportion_le_one x, empty_proportion_nonneg y]⟩
  · rw [hgleich h]
    simp [h]

/-- Emptiness with respect to exactly the sources in the inner word window. -/
def innerEmpty (m L x : ℕ) : Prop :=
  ∀ j ∈ Icc 1 L, hPlus (m + j) ≠ m + x

theorem hplus_zero_inner_empty (m L x : ℕ) (h : Hplus (m + x) = 0) :
    innerEmpty m L x := by
  intro j hj
  exact (Hplus_eq_zero_iff (m + x)).mp h (m + j) (by have := (mem_Icc.mp hj).1; omega)

theorem inner_empty_or_outside (m L x : ℕ) (hi : innerEmpty m L x) :
    Hplus (m + x) = 0 ∨ ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ hPlus q = m + x := by
  by_cases hh : Hplus (m + x) = 0
  · exact Or.inl hh
  · right
    have he : ∃ q : ℕ, 1 ≤ q ∧ hPlus q = m + x := by
      by_contra hn
      apply hh
      apply (Hplus_eq_zero_iff _).mpr
      intro q hq hland
      exact hn ⟨q, hq, hland⟩
    obtain ⟨q, hq, hland⟩ := he
    refine ⟨q, hq, ?_, hland⟩
    intro hinner
    have hj : q - m ∈ Icc 1 L := by
      have := mem_Ioc.mp hinner
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact hi (q - m) hj (by simpa only [Nat.add_sub_of_le (mem_Ioc.mp hinner).1.le] using hland)

/-- Comparison with all sources incurs exactly the cost of the external hit test. -/
theorem inner_empty_indicator_le (m L x : ℕ) :
    (if innerEmpty m L x then (1 : ℝ) else 0) ≤
      emptyIndicator (m + x) +
        if (∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ hPlus q = m + x) then 1 else 0 := by
  by_cases hi : innerEmpty m L x
  · rw [if_pos hi]
    rcases inner_empty_or_outside m L x hi with hh | ha
    · simp only [emptyIndicator, if_pos hh]
      split_ifs <;> norm_num
    · rw [if_pos ha]
      have h0 : 0 ≤ emptyIndicator (m + x) := by unfold emptyIndicator; split_ifs <;> norm_num
      linarith
  · rw [if_neg hi]
    have h0 : 0 ≤ emptyIndicator (m + x) := by unfold emptyIndicator; split_ifs <;> norm_num
    split_ifs <;> linarith

theorem mem_encode_list_iff {ds : Finset ℕ} {x₀ ell : ℕ}
    (raw : Finset (ℕ × ℕ)) (a : Fin (ds.card * (ell - x₀))) :
    a ∈ encodeList ds x₀ ell raw ↔
      ((cellsEncoding ds x₀ ell).symm a).val ∈ raw := by
  constructor
  · intro ha
    obtain ⟨b, hb, hba⟩ := mem_map.mp ha
    have heq : b = (cellsEncoding ds x₀ ell).symm a :=
      (cellsEncoding ds x₀ ell).eq_symm_apply.mpr hba
    subst b
    simpa only [mem_subtype] using hb
  · intro ha
    exact mem_map.mpr ⟨(cellsEncoding ds x₀ ell).symm a,
      by simpa only [mem_subtype] using ha, (cellsEncoding ds x₀ ell).apply_symm_apply a⟩

namespace DiscreteDistribution

def mean {A : Type} (p : DiscreteDistribution A) (f : A → ℝ) : ℝ :=
  ∑' a, p.mass a * f a

theorem mean_summable {A : Type} (p : DiscreteDistribution A) (f : A → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    Summable (fun a => p.mass a * f a) := by
  apply Summable.of_nonneg_of_le (fun a => mul_nonneg (p.nonneg a) (hf0 a))
    (fun a => ?_) p.sum.summable
  exact (mul_le_mul_of_nonneg_left (hf1 a) (p.nonneg a)).trans_eq (mul_one _)

/-- The elementary coupling inequality for a [0,1]-valued test. -/
theorem mean_global_error {A : Type} (p : DiscreteDistribution A)
    (f g : A → ℝ) (schlecht : A → Prop)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1)
    (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1)
    (hgleich : ∀ a, p.mass a ≠ 0 → ¬schlecht a → f a = g a) :
    |p.mean f - p.mean g| ≤ ∑' a, if schlecht a then p.mass a else 0 := by
  have hbad : Summable (fun a => if schlecht a then p.mass a else 0) := by
    convert p.sum.summable.indicator {a | schlecht a} using 1 <;> rfl
  have hsumf := p.mean_summable f hf0 hf1
  have hsumg := p.mean_summable g hg0 hg1
  unfold mean
  rw [← hsumf.tsum_sub hsumg]
  have hnorm := tsum_of_norm_bounded hbad.hasSum (f := fun a => p.mass a * f a - p.mass a * g a)
    (fun a => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (p.nonneg a)]
      by_cases ha : schlecht a
      · rw [if_pos ha]
        have hfg : |f a - g a| ≤ 1 := abs_le.mpr
          ⟨by linarith [hf0 a, hg1 a], by linarith [hf1 a, hg0 a]⟩
        exact (mul_le_mul_of_nonneg_left hfg (p.nonneg a)).trans_eq (mul_one _)
      · rw [if_neg ha]
        by_cases hp : p.mass a = 0
        · simp only [hp, zero_mul, le_refl]
        · rw [hgleich a hp ha, sub_self, abs_zero, mul_zero])
  simpa only [Real.norm_eq_abs] using hnorm

/-- The expectation of the finite image, evaluated literally on the raw distribution. -/
theorem mean_image_fintype {A B : Type} [Fintype B] (p : DiscreteDistribution A)
    (land : A → B) (f : B → ℝ) :
    (∑ b, (p.image land).mass b * f b) = p.mean (fun a => f (land a)) := by
  calc
    (∑ b, (p.image land).mass b * f b) =
        ∑ b, ∑' a, (if land a = b then p.mass a else 0) * f b := by
      apply sum_congr rfl
      intro b _
      exact ((p.fiber_summable land b).tsum_mul_right (f b)).symm
    _ = ∑' a, ∑ b, (if land a = b then p.mass a else 0) * f b :=
      (Summable.tsum_finsetSum (fun b _ => (p.fiber_summable land b).mul_right (f b))).symm
    _ = p.mean (fun a => f (land a)) := by
      apply tsum_congr
      intro a
      simp [ite_mul]

end DiscreteDistribution

/-- Actual plus landings of a source, before finite cell encoding. -/
def rawPlusList (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : Finset (ℕ × ℕ) :=
  if retained t then
    ((shiftIncidences ds L s t).image
      (fun dj => (dj.1, dj.2 + omega (coverIndex dj.1 n + dj.2)))).filter
        (fun dx => dx ∈ cells ds x₀ ell)
  else ∅

def plusList (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawPlusList ds x₀ ell L s n retained t)

theorem raw_plus_list_subset (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    rawPlusList ds x₀ ell L s n retained t ⊆ cells ds x₀ ell := by
  intro a ha
  unfold rawPlusList at ha
  split_ifs at ha
  · exact (mem_filter.mp ha).2
  · simp at ha

theorem plus_list_eq_ite (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    plusList ds x₀ ell L s n retained t =
      if retained t then plusList ds x₀ ell L s n (fun _ => True) t else ∅ := by
  by_cases ht : retained t
  · simp only [plusList, rawPlusList, if_pos ht, if_true]
  · simp only [plusList, rawPlusList, if_neg ht, encode_list_empty]

theorem card_plus_list_le (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    (plusList ds x₀ ell L s n retained t).card ≤
      (shiftIncidences ds L s t).card := by
  rw [plusList, card_encode_list (raw_plus_list_subset _ _ _ _ _ _ _ _)]
  unfold rawPlusList
  split_ifs
  · exact (card_filter_le _ _).trans card_image_le
  · simp

/-- Deletions incur exactly the cost given by the number of deleted incidences. -/
theorem empty_loss_plus_deletion (ds : Finset ℕ) (x₀ ell L s n k : ℕ)
    (retained : ℕ → Prop) :
    (emptyCells (fun i : Fin k => plusList ds x₀ ell L s n retained i.val)).card ≤
      (emptyCells (fun i : Fin k => plusList ds x₀ ell L s n (fun _ => True) i.val)).card +
      ∑ i : Fin k, if retained i.val then 0 else (shiftIncidences ds L s i.val).card := by
  apply (empty_loss_le_lists_differences _ _).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  rw [plus_list_eq_ite ds x₀ ell L s n retained i.val]
  by_cases hi : retained i.val
  · simp [hi]
  · simp only [hi, if_false, sdiff_empty]
    exact card_plus_list_le _ _ _ _ _ _ _ _

theorem mem_raw_plus_list_iff {ds : Finset ℕ} {x₀ ell L s n t d x : ℕ}
    {retained : ℕ → Prop} :
    (d, x) ∈ rawPlusList ds x₀ ell L s n retained t ↔
      retained t ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = t ∧
          hPlus (coverIndex d n + j) = coverIndex d n + x := by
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
      unfold hPlus
      omega
    · rintro ⟨_, hd, hx₀, hxell, j, hj₁, hjL, ht, hx⟩
      refine ⟨⟨(d, j), ⟨⟨hd, hj₁, hjL⟩, ht⟩, ?_⟩, hd, hx₀, hxell⟩
      apply Prod.ext
      · rfl
      · unfold hPlus at hx
        dsimp only
        omega
  · simp [rawPlusList, hb]

namespace PaperArray

open PaperParameter

def arithList (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  plusList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val n (retained Y gut s) i.val

def fullArithList (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  plusList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val n (fun _ => True) i.val

theorem full_arith_list_empty_iff (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (a : Fin (J Y η)) :
    a ∈ emptyCells (fullArithList Y η s n) ↔
      innerEmpty (coverIndex ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1 n)
        (LPrime Y) ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.2 := by
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a
  have hc := mem_product.mp c.property
  have hd : c.val.1 ∈ words Y η := hc.1
  have hx : c.val.2 ∈ Ioc (x0 Y) (ell Y) := hc.2
  rw [mem_empty_cells]
  change (∀ i : Fin (k Y), a ∉ fullArithList Y η s n i) ↔
    innerEmpty (coverIndex c.val.1 n) (LPrime Y) c.val.2
  constructor
  · intro h j hj hland
    let t := sourceShift c.val.1 s.val j
    have ht : t < k Y := (source_shift_lt (dilations_pos hd)
      (dilations_le hd) (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
    let i : Fin (k Y) := ⟨t, ht⟩
    apply h i
    apply (mem_encode_list_iff _ a).mpr
    exact mem_raw_plus_list_iff.mpr ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
      j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, rfl, hland⟩
  · intro h i hai
    have hcraw := (mem_encode_list_iff _ a).mp hai
    rcases mem_raw_plus_list_iff.mp hcraw with ⟨_, _, _, _, j, hj1, hjL, _, hland⟩
    exact h j (mem_Icc.mpr ⟨hj1, hjL⟩) hland

theorem omega_of_source (Y : ℝ) (s : Fin (Q Y)) (n d j t : ℕ)
    (hn : n % Q Y = s.val) (hd : 0 < d) (hj : 1 ≤ j)
    (hdt : sourceShift d s.val j = t) (hdQ : d ∣ Q Y) (hdP : d ≤ P Y)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y) :
    omega (coverIndex d n + j) = kappa Y s d t +
      meanCount Y n t + remainderCount Y n t := by
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  have hsource := fixed_shifts hd hdQ hnmod j
  rw [hdt] at hsource
  have hnt : n + t ≠ 0 := by
    rw [← hsource]
    exact Nat.mul_ne_zero hd.ne' (by omega)
  have hdiv : (n + t) / d = coverIndex d n + j := by
    rw [← hsource, Nat.mul_div_cancel_left _ hd]
  have h := omega_decomposition Y s n t d hnt hd hdQ
    ⟨coverIndex d n + j, hsource.symm⟩ hdP hn hcover hPU hrest
  simpa only [hdiv, kappa] using h

/-- Actual small, middle and large prime factors produce the same list. -/
theorem arith_list_eq_list (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (i : Fin (k Y)) :
    arithList Y η gut s n i =
      list Y η gut s i (meanCount Y n i.val + remainderCount Y n i.val) := by
  unfold arithList list plusList targetList
  congr 1
  unfold rawPlusList rawTargetList
  by_cases hi : retained Y gut s i.val
  · simp only [if_pos hi]
    congr 1
    apply image_congr
    intro dj hdj
    rcases mem_filter.mp hdj with ⟨hdj, hdt⟩
    rcases mem_product.mp hdj with ⟨hd, hj⟩
    have hw := omega_of_source Y s n dj.1 dj.2 i.val hn
      (dilations_pos hd) (mem_Icc.mp hj).1 hdt (hdQ _ hd) (hdP _ hd)
      (hcover _ hd) hPU (hrest i.val (mem_range.mpr i.isLt))
    apply Prod.ext
    · rfl
    · dsimp only
      rw [hw]
      omega
  · simp only [if_neg hi]

/-- On the good event of the full coupling, the finite lists agree
exactly with the retained arithmetic plus landings. -/
theorem model_list_eq_arith_list (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) (nz : ℕ × (Offset Y → ℕ))
    (hnz : K.law.mass nz ≠ 0)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hmodell : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t)
    (i : Fin (k Y)) :
    list Y η gut s i (poissonPathEquiv Y nz.2 i + remainderPath Y η gut s nz.1 i) =
      arithList Y η gut s nz.1 i := by
  have hn : nz.1 % Q Y = s.val :=
    (mem_filter.mp (model_coupling_on_class Y s K nz hnz)).2
  rw [list_masked_remainder]
  have hzi : poissonPathEquiv Y nz.2 i = meanCount Y nz.1 i.val :=
    (hmodell ((offsetEquivFin Y).symm i)).symm
  rw [hzi]
  exact (arith_list_eq_list Y η gut s nz.1 hn hdQ hdP hcover hPU hrest i).symm

/-- The concrete list path as a function of the common raw state. -/
def modelListsPath (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  list Y η gut s i (poissonPathEquiv Y nz.2 i + remainderPath Y η gut s nz.1 i)

theorem model_field_p_image (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y))
    (x : Fin (k Y) → Finset (Fin (J Y η))) :
    (modelField Y η gut K).P s x =
      ((K s).law.image (modelListsPath Y η gut s)).mass x := by
  change ((((K s).law.image (fun nz =>
    (poissonPathEquiv Y nz.2, remainderPath Y η gut s nz.1))).image
      (fun zw i => zw.1 i + zw.2 i)).image (fun y i => list Y η gut s i (y i))).mass x = _
  rw [DiscreteDistribution.image_composition_mass,
    DiscreteDistribution.image_composition_mass]
  rfl

/-- The finite void sum is exactly the weighted raw coupling average. -/
theorem model_field_empty_eq (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (modelField Y η gut K).empty =
      ∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => emptyProportion (modelListsPath Y η gut s nz)) := by
  rw [ReadField.empty_eq_weighted]
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * _ = _
  congr 1
  simp_rw [model_field_p_image]
  exact DiscreteDistribution.mean_image_fintype _ _ _

theorem empty_loss_arith_deletion (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :
    (emptyCells (arithList Y η gut s n)).card ≤
      (emptyCells (fullArithList Y η s n)).card +
      ∑ i : Fin (k Y), if retained Y gut s i.val then 0
        else (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card :=
  empty_loss_plus_deletion _ _ _ _ _ _ _ _

end PaperArray

end LambertDigits.Arithmetic.Model
